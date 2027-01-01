"""Verify the independent experiments and rebuild proofs into an empty directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
MODULES = "Absence Archive_Geometry Burst_Current ContactHistory Cursorless Echo_Service Joint_Repair Last_Repair Live_Answer Moving_Cut Record_Return Relay Renewal RepairOrder Repair_Current SecondObserver Shared_Time Spatial_Repair Successor_Relay Encounters Verdict GrowingPath JobLoops RepairDirection RepairCapacity FourFunctions HistoryCount ServiceComparison DirectedCurrent Components Chronology Clock Relays SharedBudgets SharedSeam CutRecovery CutBudget Toggle License Flux Lifetime Timing Parity ReturnCurrent Transfer Extremes Fanout Collision RenewalLaw HiddenCurrent SteadyWork WorkRate Recharge BankBound BankMean Film FilmBudget FilmSeed FilmSharp Traffic TrafficOverlap TrafficRenewal TrafficPath Cycle Turnover LivingRing LivingCost LivingDriver LivingGate BankCycle FourWitness FilmOdds CurrentDrive Mobility VisibleTally LoopForce PassiveReader PairParity TimedRenewal HitBudget RelativePhase PortCycle ThreeReader ThroughReader ReaderTrade BlockReader RankCut RankMass RankDecision ReadDeadline CommonReader PendingSign OddPending EndpointCost RankRisk ServiceClock Inventory PendingGap ContactMode ContactLoss LegacyMode LegacyOpening MatchingGap OrbitSign ArcCount ArcOptimal ActionCost TurnWait TurnCost TurnThreshold Roots".split()
PREVIOUS = "MistakeRoots EffectPower Fifteen Comparison ProbeBudget ProbeSharp ActiveProbe FourReadings OneContact PopulationRead SharedTurn RestartDial RestartPrice RestartRoute RoomCut RoomShape RoomPeriods ArrowCurrent ArrowSector ArrowEnergy ArrowStrict ArrowSharp".split()
ADDITIONS = "VacancyBoard VacancyOrbit VacancySheet ConeSelect ConeAlgebra ConeSymbol ConeDelivery Staggered BackAction ReceiverPhase MarkCost RenewalWindow BoxPacket PacketMass PacketBudget RenewalAudit TurnoverBit LocalWitness CompletionGate FinalChain SharedReaders SharedEvidence SharedRepair SharedDate SharedStreams SharedTrial SharedCycle Encounter EncounterProgress EncounterRadius BlockedFile WaitingRank WaitingBlocks WaitingService R67Orbit R67Witness R67Cone R67Continuation R67Use R67Chain MatchingBridge SafeStrip PastCarry WorkService DenseForce WitnessBit ContinuationBound UniformService Headline".split()
MODULES += PREVIOUS + ADDITIONS


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify():
    with TemporaryDirectory() as out:
        env = dict(os.environ, LEAN_PATH=out, LEAN_NUM_THREADS="2")
        def lean(*args):
            p = subprocess.run(['lean', *args], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               text=True)
            if p.returncode:
                sys.stderr.write(p.stdout)
                p.check_returncode()
            return p.stdout
        require("version 4.19.0," in lean("--version"), "Expected Lean 4.19.0")
        needed = set()
        for m in MODULES:
            f = m + '.lean'
            text = (ROOT/f).read_text()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide|sorryAx|unsafe)\b',text), f)
            found = re.findall(r'^(?:@\[simp\] )?(?:private )?(?:theorem|lemma)\s+(\S+)',text,re.M)
            require(len(found)==len(set(found)), f"Duplicate local theorem name in {f}")
            needed.update((m,n) for n in found)
        # Start independent files concurrently. File order is topological.
        def compile_module(m, dependencies):
            for job in dependencies:
                job.result()
            lean("-DwarningAsError=true", "-o", str(Path(out)/(m+".olean")), m+".lean")
        with ThreadPoolExecutor(max_workers=4) as pool:
            jobs = {}
            for m in MODULES:
                imports = re.findall(r"^import (\w+)", (ROOT/(m+".lean")).read_text(), re.M)
                dependencies = [jobs[i] for i in imports if i in MODULES]
                jobs[m] = pool.submit(compile_module, m, dependencies)
            for m, job in jobs.items():
                job.result()
                print("Checked", m+".lean", flush=True)
        print("Auditing transitive dependencies", flush=True)
        rows = list(map(json.loads,lean("--run","Footprint.lean",*MODULES).splitlines()))
        matched = set()
        for m, short in sorted(needed):
            names = [name for file,name,_,_ in rows if file==m and
                     (name==short or name.endswith('.'+short))]
            require(len(names)==1, f"{m}.{short} maps to {names}")
            matched.add((m,names[0]))
        require(set(r[0] for r in rows)==set(MODULES), "Missing kernel module")
        print("Replaying in a fresh kernel environment", flush=True)
        report = lean("--run","Replay.lean",*MODULES).strip()
        require(report == f"REPLAY {len(rows)} theorem declarations in {len(MODULES)} modules", report)
        index = ["file\tdeclaration\tdependencies"]
        for m,name,_,used in sorted(rows):
            if (m,name) in matched:
                index.append(f"{m}.lean\t{name}\t{', '.join(used) or 'none'}")
        require(len(index)-1==len(needed),"Nonunique declaration mapping")
        if "--index" in sys.argv:
            print("\n".join(index))
        elif (ROOT/"THEOREMS.tsv").is_file():
            expected = (ROOT/"THEOREMS.tsv").read_text().splitlines()[1:]
            require(index[1:]==[s for s in expected if s.split(".lean\t")[0] in MODULES], "Index drift")
        print(f"{len(needed)} named proofs · {report}")
        print('Transitive dependencies', sorted({ax for *_, used in rows for ax in used}))


if __name__ == '__main__':
    sources = {f.stem for f in ROOT.glob('*.lean')}
    require(sources == set(MODULES) | {'Footprint','Replay'}, "Unlisted or missing Lean module")
    require(len(set(MODULES)) == len(MODULES), "Duplicate module")
    if (ROOT/'SHA256SUMS').is_file():
        for line in (ROOT/'SHA256SUMS').read_text().splitlines():
            h, name = line.split('  ',1)
            require(Path(name).name == name and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h, name)
    actual = b''.join(subprocess.check_output([sys.executable,'-B',f], cwd=ROOT)
                      for f in ['renewal_check.py','file_check.py'])
    require(actual == (ROOT/'REPLAY28.txt').read_bytes(), 'Exact replay drift')
    print('Two integer/rational checks, 0 bytes different', flush=True)
    if (ROOT/'experiments.py').exists():
        from experiments import experiments
        from controls import controls
        from current_check import current_tests
        from bank_check import verify as verify_bank
        print(experiments(), controls(), current_tests(), verify_bank(), sep='\n', flush=True)
    if '--bank' in sys.argv:
        MODULES = 'Flux Lifetime Collision RenewalLaw HiddenCurrent SteadyWork WorkRate Recharge BankBound BankMean BankCycle FourWitness FilmOdds CurrentDrive'.split()
    elif '--current' in sys.argv:
        MODULES = "Flux Lifetime Timing Parity ReturnCurrent Transfer Extremes Fanout".split()
    elif '--new' in sys.argv or '--comparison' in sys.argv:
        required = set(PREVIOUS if '--comparison' in sys.argv else ADDITIONS)
        for m in reversed(MODULES):
            if m in required:
                required.update(re.findall(r"^import (\w+)", (ROOT/(m+".lean")).read_text(), re.M))
        MODULES = [m for m in MODULES if m in required]
    elif '--slow' in sys.argv:
        MODULES = 'Flux Lifetime Collision RenewalLaw Recharge PendingSign PendingGap ContactMode ContactLoss LegacyMode LegacyOpening MatchingGap OrbitSign ArcCount ArcOptimal ActionCost TurnWait TurnCost TurnThreshold Roots'.split()
    elif '--reader' in sys.argv:
        MODULES = 'GrowingPath Flux Lifetime Collision RenewalLaw PairParity TimedRenewal HitBudget RelativePhase PortCycle ThreeReader ThroughReader ReaderTrade BlockReader RankCut RankMass RankDecision ReadDeadline CommonReader PendingSign OddPending EndpointCost RankRisk ServiceClock Inventory PendingGap'.split()
    elif '--drive' in sys.argv:
        MODULES = 'Flux Lifetime Collision RenewalLaw HiddenCurrent SteadyWork WorkRate Recharge BankBound BankMean Film FilmBudget FilmSeed FilmSharp Traffic TrafficOverlap TrafficRenewal TrafficPath Cycle Turnover LivingRing LivingCost LivingDriver LivingGate BankCycle FourWitness FilmOdds CurrentDrive Mobility VisibleTally LoopForce PassiveReader'.split()
    elif '--path' in sys.argv:
        MODULES=[m for m in MODULES if m in ('GrowingPath','JobLoops')]
    if '--examples' not in sys.argv:
        verify()
    print('PASS')

