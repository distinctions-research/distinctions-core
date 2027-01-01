"""Build the local theorem finder from the checked catalogues, without network access."""
import argparse
import base64
import hashlib
import re
import unicodedata
from html import unescape
import csv
import json
from collections import defaultdict
from pathlib import Path

if __package__:
    from .paper_text import pages
else:
    from paper_text import pages

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'Explore.html'
THEMES = {
    'Foundations': 'Foundations', 'Formation': 'Formation', 'BeforeObservers': 'Formation',
    'Autonomy': 'Formation', 'TwoDeletions': 'Identification', 'Fifty': 'Identification',
    'Core': 'Foundations', 'Records': 'Records', 'Forgetting': 'Records', 'Arrow': 'Records',
    'Before': 'Formation', 'Scale': 'Records', 'Return': 'Records', 'Transport': 'Transport',
    'Front': 'Transport', 'Flight': 'Transport', 'Reverse': 'Transport', 'Cones': 'Transport',
    'Radiation': 'Gravity', 'Collision': 'Gravity', 'Gravity': 'Gravity', 'Closure': 'Access',
    'Observer': 'Access', 'Work': 'Access', 'Physics': 'Access', 'Blind': 'Memory',
    'Memory': 'Memory', 'Fresh': 'Memory', 'Dimension': 'Memory', 'Comparison': 'Memory',
    'Intertwiner': 'Memory', 'Marginals': 'Memory', 'Emergence': 'Records', 'Probe': 'Access',
    'Capacity': 'Access', 'Checks': 'Foundations',
}
QUESTIONS = [
    ('replacement', 'Can a system build, repair and pay for itself as its parts are replaced?',
     'Find one local rule that discovers useful differences, builds a way to compare them and preserves an unknown state through losses.',
     'The paper treats forming a reference and transferring a quantum state separately. The cost of keeping up with noisy comparisons remains open.'),
    ('accounts', 'Can two flight times recover a generator reliably with noisy data?',
     'Control near-aliasing with explicit spectral bounds.',
     'The two-time identification theorem uses exact expectations.'),
    ('listener', 'Which renewal rules exclude an early phase signal?',
     'Test the available controls on the organized state.',
     'The clock construction starts with an installed comparison.'),
    ('weight', 'When can the operating charge be assigned to local regions?',
     'Compare strain and recoil under several preparations.',
     'A complete account of a whole apparatus alone gives no local stress law.'),
    ('dark', 'What does a small positive payment imply about hidden channels?',
     'Seek a quantitative lower bound on a calibrated mass band.',
     'The exclusion argument requires exact silence.'),
]


def rows(name):
    with (ROOT / 'maps' / (name + '.tsv')).open(encoding='utf-8') as src:
        return list(csv.DictReader(src, delimiter='\t'))


def page_index(systems):
    """Map each word to its pages across the papers in catalogue order."""
    papers, hits = [], defaultdict(list)
    number = 0
    for row in systems:
        start = number
        for body in pages(ROOT / row['text']):
            # Rejoin words broken across lines by the PDF typesetter.
            body = re.sub(r'(?<=\w)-\n[ \t]*(?=\w)', '', body)
            words = re.findall(r'[^\W_]+', unicodedata.normalize('NFKC', body).lower())
            for word in set(words):
                hits[word].append(number)
            number += 1
        if not 1 <= int(row['page']) <= number - start:
            raise ValueError('Missing evidence page for ' + row['pdf'])
        papers.append(['s-' + row['id'], row['terms'], number - start])

    def encode(numbers):
        # Five bits per printable character starting at ASCII 48. Bit 5 signals a continuation.
        # Page deltas tend to be small, so most take just one character.
        previous = 0
        chars = []
        for page in numbers:
            delta, previous = page - previous, page
            while delta >= 32:
                chars.append(chr(48 + 32 + delta % 32))
                delta //= 32
            chars.append(chr(48 + delta))
        return ''.join(chars)

    return papers, {word: encode(hits[word]) for word in sorted(hits)}


def build():
    # Card fields: key, theme, evidence, title, text, method, scope, links, related IDs, symbols.
    cards = []
    def link(path, text='', line=''):
        if path in ('-', ''):
            return []
        if not (ROOT / path).resolve().is_relative_to(ROOT) or not (ROOT / path).is_file():
            raise ValueError(f'Missing or invalid source {path}')
        return [[path + ('#L' + line if line else ''), text or path.split('/')[-1]]]

    decls = rows('lean/declarations')
    locations = {r['name']: (r['path'], r['line']) for r in decls}
    systems = rows('systems')
    for r in systems:
        source = r['source_edition']
        links = link(r['pdf'], 'Read paper')
        links += [[r['pdf'] + '#page=' + r['page'], 'Result · p. ' + r['page']]]
        links += link(r['text'], 'Plain text')
        if source != '-':
            links += link(source.replace('paper.tex', 'README.md'), 'Reading guide')
            links += link(source, 'TeX')
        if r['declaration'] != '-':
            path, line = locations[r['declaration']]
            if path != r['lean_file']:
                raise ValueError('Mismatched source for ' + r['declaration'])
            links += link(path, 'Lean · line ' + line, line)
        else:
            links += link(r['lean_file'], 'Related Lean source')
        cards.append(['s-'+r['id'], r['theme'].title(), 'Paper', r['title'],
                      r['question_or_result'], r['technique'], r['scope'], links,
                      ['s-'+x for x in r['see_also'].split(',') if x!='-'], r['declaration'],r['lean_scope']])
    for key, question, method, scope in QUESTIONS:
        src = next(c for c in cards if c[0] == 's-'+key)
        links = [p for p in src[7] if p[1] in ('Read paper', 'Reading guide', 'Plain text')]
        if key == 'replacement':
            links = [[src[7][0][0] + '#page=24', 'Open question · p. 24'], src[7][2]]
        cards.append(['q-'+key, src[1], 'Open problem', question, '', method,
                      scope, links, [src[0]], ''])
    for r in rows('foundations'):
        status = {'open':'Open problem', 'lean':'Lean result', 'guide':'Guide',
                  'paper':'Paper','empirical':'Experiment'}[r['status']]
        tag = 'Identification' if r['id'].startswith('open-') and r['id']!='open-pair' else 'Foundations'
        loc = r['locator']
        links = link(r['source'], 'Source' + (' · '+loc if loc != '-' else ''))
        if r['lean_file'] != r['source']:
            links += link(r['lean_file'], 'Related Lean source')
        related = ['f-'+v.split('=')[1] for v in r['relations'].split() if '=' in v]
        cards.append(['f-'+r['id'], tag, status, r['statement'], '', r['technique'],
                      r['scope'], links, related, r['declarations']])

    cards.append(['geometry', 'Transport', 'Paper', 'The Geometry of Possible Interactions',
                  'Which part of a dispersion band sets the fastest signal?',
                  'Compare free packets and weighted propagation bounds.',
                  'One mobile particle in a smooth limit. Vacuum dynamics are a separate input.',
                  link('Interaction/Geometry.pdf','Paper') + link('Interaction/README.md','Guide')
                  + link('Interaction/experiments/Interaction_Lab.html','Offline lab'),
                  ['s-front','s-accounts','s-horizon'], ''])
    for key, title, method, scope in [
        ('pivot', 'Can three static settings recover a generator?', 'Phase recovery from interference around a pivot.',
         'Needs labelled spectral data, a nonzero pivot and an independent pair of shifts.'),
        ('cost', 'Why can the directional curvature term disappear?', 'Compare the directional slopes of two interval probabilities.',
         'The equal-charge model assumes small-interval expansions and does not give a field equation.')]:
        cards.append([key, 'Access' if key=='pivot' else 'Gravity', 'Working argument',
                      title, '', method, scope, link('Interaction/README.md','Derivation')
                      + link('Interaction/coefficients.py', 'Exact checks'), ['geometry'], ''])

    cards.extend([
        ['theory', 'Formation', 'Guide', 'What survives when every part is replaced?',
         'Start with a population that repairs itself. Follow the costs of forming a shared reference, keeping a sensor calibrated and replacing the original parts.',
         '', 'Each model supplies different resources and rules for contact.',
         link('THEORY.md', 'Explore the theory'),
         ['s-formation', 's-autonomy', 's-startup', 's-replacement', 'q-replacement'], ''],
        ['lamp', 'Foundations', 'Guide', 'How many signals does the lamp need?',
         'Two switches are upstairs. You can flip one from below. What must a friend tell you before leaving so you can always tell whether the light is on?',
         'List the answers now and after a press. Count the different rows.', '',
         link('Guide/Lamp.md', 'Work it out') + link('Books/What_a_World_Must_Remember.md', 'Read the monograph'),
         ['f-rows', 'f-factor', 'monograph'], ''],
        ['disk', 'Memory', 'Guide', 'Why the disk drops out',
         'A disk has room for two perfectly distinguishable messages. What goes wrong when a second box records the answer?',
         'Separate the argument for a ball from the one that selects its dimension.',
         'These dimensions count coordinates of a single memory.',
         link('Guide/Memory.md', 'The two-box experiment') + link('distinctions-lean/MEMORY_GEOMETRY.md', 'Proof guide'),
         ['s-register', 's-three', 'm-Distinctions.Memory.Registration.geometry',
          'm-Distinctions.Memory.Registration.bit_or_three'], ''],
        ['journey', 'Foundations', 'Guide', 'How the Question Changed',
         'Three books record every permitted pair of answers. Can we tell whether the world they describe had four objects or eight?',
         '', 'Fourteen episodes from the first response table to Triad, the geometry of sharing and the instruments that keep the record.',
         link('Books/How_the_Question_Changed.md', 'Read the journey') + link('Books/How_the_Question_Changed.pdf', 'PDF') + link('Books/README.md', 'Chapter guide'),
         ['monograph', 'p-02'], ''],
        ['monograph', 'Foundations', 'Guide', 'What a World Must Remember',
         'A lamp is on. Will it go out if you flip one switch? The difference between those two questions leads to memory geometry and to clocks that can register the order of events.',
         '', 'Chapter notes distinguish the assumptions of each model and the formal proofs.',
         link('Books/What_a_World_Must_Remember.md', 'Read the monograph') + link('Books/What_a_World_Must_Remember.pdf', 'PDF') + link('Books/README.md', 'Chapter guide'),
         ['geometry', 'receipt-price', 's-accounts'], ''],
        ['receipt-price', 'Gravity', 'Paper', 'The Cost of Measuring Geometry',
         'Can an apparatus change the dynamics of the geometry it measures?',
         'Compare the curvature response with the inertia of a volume-preserving shear.',
         'Conditional on a common conservative generator. Its autonomous realization is open.',
         link('Books/Gravity/The_Cost_of_Measuring_Geometry.pdf','Paper')
         + link('Books/Gravity/README.md','Guide') + link('Books/Gravity/Gravity_Cost_Lab.html','Offline lab'),
         ['cost', 's-weight'], ''],
    ])

    cards.extend([
        ['impact', 'Foundations', 'Guide', 'Why the results matter',
         'An interval and a disk can each store two messages. Requiring a reversible reader that leaves a trace rules out the disk. A three-dimensional ball survives.',
         'Recover a continuous family of readers, then use the resulting motion to cover the boundary.',
         'The theorem assumes the stated registration, composition and spectator laws. It counts directions in one memory.',
         link('maps/IMPACT.md','Results and limits') + link('Books/README.md','Books'),
         ['s-three', 'monograph', 's-autonomy', 's-rank', 'contact', 'returns',
          'm-Distinctions.Memory.Registration.bit_or_three'], ''],
        ['returns', 'Memory', 'Guide', 'What can one returning record certify?',
         'A packet tests exactly its orbit span. A persistent receiver mode forces a stationary marginal.',
         'Sum squared losses and factor the full-rank mode.',
         'The matrix proof assumes normalized block columns. Mixing and asymptotic selection need further arguments.',
         link('Books/RETURNS.md','Proof guide') + link('Books/check_review.py','Small tests'),
         ['ready', 'recoil', 'm-Distinctions.Observer.Receiver.matched_receiver',
          'm-Distinctions.Observer.Receiver.wrong_adjoint', 'm-Distinctions.Observer.ReturnLoss.persistence_iff_span',
          'm-Distinctions.Observer.DarkPort.time_average_bound'], ''],
    ])
    observer = 'm-Distinctions.Observer.'
    clock_guide = link('Books/CLOCKS.md','Read the proof guide')
    cards.extend([
        ['pairings', 'Memory', 'Guide', 'Who has the other half?',
         'What makes a list of possible Bell pairings expensive to represent?',
         'Count cycles, pack well-separated matchings and bound the dimension of a Hamming ball.',
         'The service gate needs reserved storage. The uniform packing and leakage bounds remain open.',
         link('Guide/Pairings.md','Follow the proof'),
         ['noise','returns','sharing-gate'] + [observer + x for x in ('MatchingRate.entropy_iff_cover',
             'MatchingRate.entropy_iff_span','MatchingRate.entropy_iff_collision','Pairing.overlap_eq')], ''],
        ['sharing-gate', 'Memory', 'Guide', 'One arrival and two readers',
         'A qubit arrives in state zero. Each reader sees zero with probability five sixths.',
         'Compute both reduced channels and extend the prescribed service columns to one reversible unitary.',
         'The queue and uniform window proofs still need to be joined to the evolving source.',
         link('Guide/Pairings.md','Inspect the gate assumptions'),
         ['pairings','phase-return'] + [observer + x for x in ('ServiceGate.public',
             'ServiceGate.sharing_gate','ServiceGate.age_gate','ServiceGate.Rank.counting',
             'ServiceGate.Leak.rank_fraction','ServiceGate.Queue.stationary','ServiceGate.Window.scan')], ''],
        ['ring-size', 'Memory', 'Guide', 'How small a world can reproduce the recording?',
         'A local observer following an adaptive rule can see exactly the same history on a finite ring and an infinite line. With a local inverse the sharp size for one run is smaller.',
         'Copy the middle of the run, replay its first half backward and prove the choices repeat. A binary wave forces the size.',
         'Full window and controller record. With the launch fixed before a private choice, the full cone returns.',
         link('Guide/RingSize.md','Read the argument') + link('Labs/Twin.html','Run the experiment'),
         [observer + x for x in ['RallyTwin.reversible', 'RallyTwin.Odd.Wave.sharp', 'RallyTwin.blind', 'RallyTwin.Choices.minimax', 'RallyTwin.Game.three_sites', 'RallyTwin.ordinary']], ''],
        ['two-routes', 'Memory', 'Guide', 'Why half an exchange?',
         'Above 9/10 listed coverage, three axes are forced in the sharp test model. A different argument can select square-root exchange without a two-visit deadline.',
         'Count orthogonal words. For the exchange problem follow either rare branches or persistent places.',
         'The listed gap does not fix a physical gate. The terminal reading assumes persistent slots and a tracial companion.',
         link('Guide/TwoRoutes.md','Read the argument') + link('Labs/Carriers_Lab.html','Run the experiment'),
         [observer + x for x in ['RallyCarriers.fair_side', 'WitnessAccess.Model.Renewal.ninety', 'WitnessAccess.Model.parity_from_jordan', 'SustainSlot.minimum_counts']], ''],
        ['bounded-test', 'Memory', 'Guide', 'A failure somewhere in the whole box',
         'With the specified finite preparation law the probability of at least one miss in the test box exceeds 48 percent.',
         'Reflection bounds a single choice. Separated endpoints must make compatible choices except on a controlled set.',
         'The figure concerns the whole box. Translating microscopic data to the event counts requires additional hypotheses.',
         link('Guide/BoundedTests.md','Read the argument') + link('Labs/Two_Directions_Lab.html','Run the experiment'),
         [observer + x for x in ['RallyFormation.formation', 'WitnessGas.Echo.Line.Count.formation']], ''],
        ['crossing-trails', 'Memory', 'Guide', 'Why do the same two bodies meet again?',
         'The chance of another encounter rises from 7/36 initially to one half after three returns. The trail modifies the next approaching partners.',
         'Count the two trails together, then bound the missing tail by a Fibonacci recurrence.',
         'Three marks on supplied trajectories with uniform boundary draws. A net work rate would need prices for the reversed encounters.',
         link('Guide/Recontact.md','Read the argument'),
         [observer + x for x in ['RallyGas.Trail.return_law', 'RallyGas.Trail.mean_certificate', 'RallyGas.Trail.long_runs']], ''],
        ['lost-marks', 'Memory', 'Guide', 'When a repaired pair loses its advantage',
         'After three reunions the ordering of two return probabilities reverses even though both quantum channels have been restored.',
         'Pair reverse histories and keep the full mark values, including the bits hidden by the difference.',
         'Independent uniform flank inputs at each step. A different sampling law can change the ranking.',
         link('Guide/Travelers.md','Read the argument'),
         [observer + x for x in ['Lost.Gas.reversal', 'Lost.Gas.regeneration', 'Lost.Gas.means']], ''],
        ['working-pair', 'Memory', 'Guide', 'When the reader disappears',
         'Two other particles can now answer the question. Only eight of the 4096 histories compatible with the observed successor used this particular relay.',
         'Reverse the encounters and enumerate compatible parent pairs. Follow departures across the next cut.',
         'Exact counts and series assume the specified stream geometry and independent boundary keys.',
         link('Guide/Successor.md','Read the argument'),
         [observer + x for x in ['RallyTransfer.successor_posterior', 'RallyTransfer.working_count', 'RallyTransfer.route_rates', 'RallyTransfer.accounting']], ''],
        ['paid-population', 'Memory', 'Guide', 'The delivery that trains the next reader',
         'Can a system pay for its own replacement? A four-port exchange uses the same job to build a reader, route a load and earn the next attempt. One population serves through complete turnover.',
         'Follow the seven outcomes on one sequence of draws. Track receipts, incoming charge and the identities of the original occupants.',
         'Uniform mixing, fresh input, charged supply with spent probability 1/64, a capped reserve and three units per delivery. The weaker supply has a separate upper bound on lifetime.',
         link('Guide/Recruitment.md','Read the argument') + link('Reader/population.html','Run the population'),
         ['turnover', 'repeat-trip', 'places'] + [observer + x for x in ('Recruit.MixedSites.billion', 'Recruit.MixedSites.sustain', 'Recruit.MixedSites.billion_sales', 'Recruit.population', 'Recruit.MixedSites.joint', 'Recruit.insolvency', 'Recruit.recycled', 'Recruit.replenish', 'Recruit.carry_twice', 'Recruit.PilotTest.blind_budget', 'Recruit.same_reports', 'Recruit.gate_kernel', 'Recruit.current', 'Recruit.drift', 'Recruit.residual')], ''],
        ['turnover', 'Memory', 'Guide', 'Has every occupant been replaced?',
         'A newcomer can have exactly the sign of the person who left. Mark each original reader and clear the mark on departure.',
         'Count matching pairs among the remaining sites and bound the expected number of flags.',
         'The draw must have the given conditional charged masses. Sampling is without replacement within each attempt.',
         link('Guide/Turnover.md','Read the argument'),
         ['paid-population'] + [observer + x for x in ('Recruit.MixedSites.all_replaced', 'Recruit.MixedSites.sustain', 'Recruit.MixedSites.joint')], ''],
        ['places', 'Memory', 'Guide', 'How a place begins',
         'When can one other reader match the best joint test? The surviving signal is the pair average under a finite set of challenges.',
         'Polarize support in three directions and remove four diagonal blocks.',
         'Late projection and score tests are inputs. The faithful third-site action requires a separate argument.',
         link('Guide/Places.md','Read the argument'),
         ['slots', 'paid-population'] + [observer + x for x in ('Places.Weight.projected_pair', 'Places.Supported.partial_trace', 'Places.outside_kernel')], ''],
        ['slots', 'Memory', 'Guide', 'When does a place keep a sign?',
         'An alternating line spreads a sign over an orbit of slots. One completed pair can retain half of the sign locally.',
         'Extract two interchanges and average the orbit under the crossing action.',
         'The starting model has ordered slots and a specified pair operation.',
         link('Guide/Slots.md','Read the argument'),
         ['places'] + [observer + x for x in ('SustainSlot.Line.extraction_iff', 'SustainSlot.Line.fixed_mean', 'SustainSlot.Line.bias_bound', 'SustainSlot.Line.completed_pair')], ''],
        ['record-price', 'Records', 'Guide', 'How much does trustworthy evidence cost?',
         'When can a passing pair be mistaken for the remains of an earlier collision? The joint arrival frequency matters.',
         'Invert the latest layers, then compare the actual input distribution with the minimizing independent batch.',
         'The activity bound assumes a quiet limit. It does not prove convergence of the process.',
         link('Guide/Evidence.md','Read the argument'),
         ['places', 'recurrent-arrow'] + [observer + x for x in ('SustainEcho.recover_noisy', 'SustainEcho.Supply.quiet_bound', 'SustainEcho.Supply.Batch.rigidity')], ''],
        ['first-trip', 'Records', 'Guide', 'How often does a job make the trip?',
         'Count the physical launches that make a specified four-turn journey at every span. At span four one in 32,768 qualifies.',
         'Fill the legal columns from upstream and follow the same occupied wire.',
         'The input sites are independent and uniform. The work ports and collision rule are given.',
         link('Guide/Trip.md','Read the argument'),
         ['fourth-turn', 'repeat-trip'] + [observer + x for x in ('WitnessTurn.Route.Trip.Cut.experiment', 'WitnessTurn.Route.Trip.Road.return_path', 'WitnessTurn.Route.Trip.Road.omission')], ''],
        ['repeat-trip', 'Records', 'Guide', 'Who gets to see the next meeting?',
         'How much of a shared past can a traveler verify? When the late verdict alone pays three the repeat route cannot pay a unit toll.',
         'Count free upstream controls and telescope the ordered response bits.',
         'The later decision count uses the given binary response family. Off-route work may also be useful.',
         link('Guide/Reunion.md','Read the argument'),
         ['first-trip', 'paid-population'] + [observer + x for x in ('Reunion.Fresh.access', 'Reunion.Fresh.fare', 'Reunion.Decision.rank', 'Reunion.Decision.reads_failure', 'Reunion.Decision.fair')], ''],
        ['paired-pulses', 'Records', 'Guide', 'Choosing a route with paired pulses',
         'When can two binary schedules distinguish the longest period on a sixteen-site route? The answer changes between 353 and 354 tours.',
         'XOR the tests on four periods and give a pair of columns that works at the next horizon.',
         'The packed degree-344 generator and schedule class are fixed. The controller is supplied.',
         link('Guide/Pulse.md','Read the argument'),
         ['repeat-trip', 'record-price'] + [observer + x for x in ('RoutePulse.Sixteen.impossible', 'RoutePulse.Sixteen.witness', 'RoutePulse.select', 'Lifetime.Entry.bound')], ''],
        ['fourth-turn', 'Records', 'Guide', 'Three turns force a fourth',
         'A returning job follows a route set by disagreements. At spans 2, 4, 8 and subsequent doublings its qubit returns intact.',
         'Shorten both legs together. Square the delay filters to cancel the four corner words. At other spans pair successes with failures.',
         'Finite wired patches with a prescribed response. The turn test conditions on three earlier turns and straight passages. A conditional rate needs a positive count.',
         link('Guide/FourthTurn.md','Follow the job'),
         ['disagreement','resident'] + [observer + x for x in (
             'WitnessTurn.Route.scale_law','WitnessTurn.Route.legs','WitnessTurn.Echo.restoration',
             'WitnessTurn.scalar_scale','WitnessTurn.scalar_toggle','WitnessTurn.Route.population_half')], ''],
        ['four-questions', 'Memory', 'Guide', 'Four questions that force a fifth',
         'Protect two readings on each memory. Unless each side has three axes with one relative orientation, a permanent bit escapes every single and paired report.',
         'Take a limit of returning powers and multiply commuting sharp tests. Equal weights on opposite orientations hide the bit even when their dimensions differ.',
         'The argument needs all real density matrices, Clifford axes and compact nonexpanding dynamics. The axes label memory tests.',
         link('Guide/FourQuestions.md','Read the proof') + link('Reader/bit.html','Try the two-axis example'),
         ['resident', 'disagreement'] + [observer + x for x in (
             'Witness.Pair.four_questions','Witness.Core.residual',
             'Witness.Channel.preserve','Witness.Pair.two_sectors',
             'Witness.Example.counterexample','Witness.Pair.exact_reports')], ''],
        ['resident', 'Access', 'Guide', 'Who finishes an interrupted exchange?',
         'Two signals meet again on different sites. Exact delivery across the intervening turns restricts a unitary control to an imaginary unit times a sign operator.',
         'Contract the middle matrix indices to cancel two turns. Changing one intervening job then tests whether the controls commute at the shared site.',
         'For the specified gate, a chance guarantee on every product input forces three quarters. This requires both routes and a faithful representation.',
         link('Guide/Resident.md','Read the proof'),
         ['four-questions', 'recurrent-arrow'] + [observer + x for x in (
             'WitnessAccess.Resident.delivered_square','WitnessAccess.Resident.delivery_iff_transport',
             'WitnessAccess.Resident.sign_factor','WitnessAccess.Resident.double_turn',
             'WitnessAccess.Resident.transported_algebra','WitnessAccess.Resident.product_spectrum',
             'WitnessAccess.Resident.calibrated','WitnessAccess.Signal.Control.parity_eq','WitnessAccess.Model.Renewal.ninety')], ''],
        ['disagreement', 'Records', 'Guide', 'How long can a repaired pair stay quiet?',
         'Two travelers can agree in public and still finish both original jobs. For an intact packet, a run of quiet visits followed by two mismatches minimizes the expected count at a uniform stopping visit.',
         'Charge each quiet visit from earlier launches. Each additional launch accounts for two distinct failures. A reversible cycle reaches the bound at every horizon.',
         'The comparison fixes the ratio of quiet states to launches and assumes stationary window statistics. The gate starts with an idle label.',
         link('Guide/Disagreement.md','Read the proof'),
         ['home-ring', 'merger'] + [observer + x for x in (
             'WitnessRepair.Window.Cycle.minimum','WitnessRepair.work_preserved',
             'WitnessRepair.four_labels','WitnessRepair.Window.price',
             'WitnessRepair.Fixed.realize','WitnessRepair.Window.forced')], ''],
        ['merger', 'Formation', 'Guide', 'Where can an isolated failure go?',
         'In a reversible device with seven labels, a lone discrepancy surrounded by zeros reappears on two of every three visits. Outside traffic cannot remove it.',
         'Extend a quiet inverse neighborhood to a quiet row. A quiet center would then have been quiet at the preceding visit, all the way back to launch.',
         'The construction protects initial zeros and assumes a local inverse. Recruiting other sites to carry a discrepancy changes the problem.',
         link('Guide/Merger.md','Read the proof'),
         ['disagreement', 'fixation'] + [observer + x for x in (
             'WitnessMerge.Shield.fixed','WitnessMerge.Seven.compile_launch',
             'WitnessMerge.Shield.island_floor','WitnessMerge.Shield.preparation',
             'WitnessMerge.Shield.every_step','WitnessMerge.Line.fifo',
             'WitnessMerge.Debt.commonService')], ''],
        ['recurrent-arrow', 'Access', 'Guide', 'Can a short run reveal how the records were prepared?',
         'A repeated test between neighbors leaves at most two ways to prepare the interior of the block. The travelers either issue today’s comparison or receive it from an earlier visit.',
         'Track the two discrepancies as waves. Overlapping squares fix one choice per parity, a link joins the choices, and four inverse steps recover the initial records.',
         'The comparison history must satisfy the wave law, separation and overlap tests. The finite probability estimates need additional sampling assumptions.',
         link('Guide/RecurrentArrow.md','Read the proof'),
         ['shared-arrow', 'resident'] + [observer + x for x in (
             'WitnessGas.Echo.Line.classify','WitnessGas.Echo.Line.choice',
             'WitnessGas.Echo.Cross.coordinates','WitnessGas.Echo.Line.link_count',
             'WitnessGas.Echo.Line.Count.million','WitnessGas.Deadline.exact_schedule')], ''],
        ['fixation', 'Formation', 'Guide', 'Can neighbors agree more and more often without ever settling?',
         'Neighboring disagreements vanish in probability. Yet almost surely each traveler on a countable list of prescribed routes sees infinitely many changes of sign.',
         'A final plus somewhere and a final minus somewhere are equally likely invariant events. Late agreement rules out their coexistence, so ergodicity rules out both.',
         'Exchanging the signs at the same dates must preserve the law. The disagreement bound must hold along each route and its translates. Adaptive routes require another argument.',
         link('Guide/Fixation.md','Read the proof'),
         ['merger', 'formation-read'] + [observer + x for x in (
             'WitnessFormation.Fixation.observers','WitnessFormation.Fixation.no_settling',
             'WitnessFormation.Odd.robust','WitnessFormation.Cones.two_cones',
             'WitnessFormation.Archive.necessary','WitnessFormation.Archive.full')], ''],
        ['shared-arrow', 'Access', 'Guide', 'Can a common record pick a direction of time?',
         'The arrow of time in a single-pass tape experiment. Two readers can use either pair. Perfect agreement becomes exponentially unlikely under opposite launches.',
         'Pair histories on each hidden bit. Equal row sums and reciprocal scores give the golden ratio.',
         'Definite classical reports. Heat requires a reference weight ratio.',
         link('Guide/SharedArrow.md','Read the proof') + link('Reader/arrow.html','Try the tape'),
         ['echoes','return-view','orientation'] + [observer + x for x in
          'ReturnPath.opposing ReturnPath.transfer ReturnPath.paired_sum ReturnPath.Tight.sharp ReturnArrow.endpoint ReturnArrow.alignment ReturnArrow.cold_success ReturnArrow.tie'.split()], ''],
        ['echoes', 'Access', 'Guide', 'When a signal returns too soon',
         'Changing a delay by one round saves 194 exports. Three more rounds bring back 65.',
         'Count unresolved duties on every interval. Serve the latest echo first.',
         'Classical reversible storage with specified arrival times.',
         link('Guide/Echoes.md','Try the six-cell example'),
         ['return-view'] + [observer+x for x in
          'ReturnEcho.Calendar.dated ReturnEcho.Calendar.optimal ReturnEcho.minimum_packets ReturnEcho.delayed_rate'.split()], ''],
        ['return-view', 'Access', 'Guide', 'How far away is the answer that clears a bit?',
         'At delay r the required sign is 2r sites behind the moving report.',
         'Find two locally identical histories with opposite reports.',
         'The gate must return the visible array unchanged. No relays.',
         link('Guide/ReturningRecords.md','Inspect the reachable view'),
         ['home-ring', 'reusable'] + [observer+x for x in
          'ReturnErase.direct ReturnRole.unique_up_to_global_flip ReturnStar.shared_orientation ReturnFlight.Run.ring_forced ReturnCharges.exit_iff ReturnMiss.deadline'.split()], ''],
        ['home-ring', 'Access', 'Guide', 'When does a record come home?',
         'A single changed bit can take four laps to return on an even ring and eight on an odd one.',
         'Track three local quantities. Compare a single two-bit word to test the full return on an even ring.',
         'A reversible rule on a fixed ring transports every discrepancy. It preserves prepared agreement.',
         link('Guide/Home.md','See why') + link('Reader/ring.html','Follow a bit'),
         ['return-view','echoes'] + [observer+x for x in
          'ReturnHome.read_again ReturnHome.borrow ReturnHome.test_one_cut ReturnHome.odd_ring ReturnHome.Defect.cannot_heal ReturnHome.Defect.prepared_count ReturnHome.Defect.independent_count ReturnHome.Defect.hidden_bank ReturnHome.Orbit.one_probe ReturnHome.Orbit.sharp'.split()], ''],
        ['reusable', 'Access', 'Guide', 'Can two records do another job without a reset?',
         'Three freshness tests leave 48 rules. Two survive after fixing a convention and an origin.',
         'Classify permutations of the four two-bit words, then count information on each diagonal.',
         'A fresh comparison may still depend on the joint past.',
         link('Guide/MakingRoom.md','Follow the slips'),
         ['seven-gates'] + [observer+x for x in
          'ReturnRoom.Mask.forty_eight ReturnRoom.Mask.square ReturnRoom.Errors.sharp ReturnRoom.Loan.forced ReturnRoom.Loan.bell_score ReturnRoom.Frame.service ReturnRoom.uniform_clearance'.split()], ''],
        ['seven-gates', 'Access', 'Guide', 'Who gets the qubit?',
         'Seven binary tests determine a three-qubit gate in a family of interrupted exchanges.',
         'Compare two successful placements for the same ordered pair of ports.',
         'Exact outcomes, fixed exchange generators and a short direct contact.',
         link('Guide/InterruptedGate.md','Compare the seven timings'),
         ['loan',observer+'ReturnCarrier.seven',observer+'ReturnCarrier.two_ways'], ''],
        ['orientation', 'Access', 'Guide', 'Which end supplied the memory?',
         'Does the same record imply the same momentum history?',
         'Bound the middle kicks and account for information in the source and controller.',
         'The finite entropy proof requires a separate outgoing floor.',
         link('Guide/Orientation.md','Follow the source'),
         ["visits","partners"] + [observer + x for x in
             'EncounterRecoil.estimate EncounterRecoil.balanced EncounterRecoil.zero_ends EncounterEntropy.balance EncounterEntropy.finite_comparison EncounterDefect.defect_gram EncounterDefect.trace_square EncounterTurn.scheduled_of_constraints EncounterTurn.cancellation EncounterTurn.signed_sharp'.split()], ''],
        ['visits', 'Access', 'Guide', 'What does the sixth visit buy?',
         'How much error do finite spin sectors force?',
         'Compare the rank bound with explicit permutations at sixteen spins.',
         'Independent arms use the prescribed response table and spin decomposition.',
         link('Guide/SecondEncounter.md','Compare spin counts'),
         ["sixteenth","carried"] + [observer + x for x in
             'Encounter.disk Encounter.different_arms Encounter.one_layer EncounterCycle.Track.minimal EncounterCycle.six_best EncounterCycle.six_bounds EncounterCycle.comparison EncounterCycle.Priority.successor'.split()], ''],
        ['sixteenth', 'Access', 'Guide', 'Why one sixteenth stays ready',
         'Can tilted projections avoid permanent readiness?',
         'Pair the imaginary overlaps and count the common space four extra times.',
         'Exact operator equality gives the rank formula. The error floor needs a spectral sample.',
         link('Guide/FiveVisits.md','Check the two-turn identity'),
         ["visits"] + [observer + x for x in
             'Encounter.four_return Encounter.monitored Encounter.sixteenth Encounter.telescope Encounter.moments Encounter.floor_of_zero'.split()], ''],
        ['carried', 'Access', 'Guide', 'Who carries the angular record?',
         'Can changing only a joint correlation spoil a trade?',
         'Swap a local record and use two error scores to infer the lost weights.',
         'The operating directions, spin pair and angular data travel together in the intact case.',
         link('Guide/AngularRecord.md','Compare the two scores'),
         ["partners"] + [observer + x for x in
             'EncounterAngular.least EncounterAngular.recover EncounterAngular.losses EncounterAngular.identify'.split()], ''],
        ['loan', 'Access', 'Guide', 'Can two busy neighbors lend to each other?',
         'Can a lender remain occupied throughout an exchange?',
         'Force the binary rule and route opposite work factors in parallel.',
         'A ray deadline alone gives no guarantee for a particular job.',
         link('Guide/Lending.md','Follow the loans'),
         ["access-visit","partners"] + [observer + x for x in
             'EncounterLoan.classify EncounterLoan.Cut.deadline_iff EncounterLoan.three_quarters EncounterLoan.reciprocal'.split()], ''],
        ['partners', 'Access', 'Guide', 'When the partners change',
         'How much does one successful operation guarantee on two promises?',
         'Tilt one row toward a distributed input. Trace actual job identities separately.',
         'The traffic tables are prescribed and the quantum inputs are scored separately.',
         link('Guide/Partners.md','Inspect the overlap'),
         ["sweep"] + [observer + x for x in
             'EncounterPartner.cartesian EncounterPartner.stationary EncounterPartner.optimum EncounterTraffic.first_compulsory EncounterTraffic.sharp'.split()], ''],
        ['sweep', 'Access', 'Guide', 'Five chances to meet',
         'Can a job revisit old cores while both streams meet their deadlines?',
         'Trace the two forced trades on opposite sides of a moving pair.',
         'The lower colors repeat 011 and extra upper routing fixes both flanking sites.',
         link('Guide/Renewal.md','Replay eight contacts'),
         ["access-visit","parity-path"] + [observer + x for x in
             'Renewal.Sweep.every_cycle Renewal.Sweep.cycle Renewal.Sweep.deadlines Renewal.Sweep.snapshot_gap Renewal.Sweep.obstruction Renewal.Sweep.undo_shifted_row MotionRank.operates MotionRank.two_thirds MotionRank.exact_support'.split()], ''],
        ['access-visit', 'Access', 'Guide', 'Borrow a register and give it back',
         'When must a sender find room for two copies of the old work?',
         'Force orthogonal programs from one receiver visit. Compare the two exchange sectors.',
         'The sender preserves the bit and the receiver visits only once.',
         link('Guide/Access.md','Check the visit order'),
         ["sweep","writer-angle","port-return"] + [observer + x for x in
             'AccessVisit.criterion AccessVisit.necessary AccessVisit.second_visit Borrow.packet_criterion Borrow.Stock.minimum Borrow.Stock.weight_four RenewalCut.coherent_iff RenewalCut.density'.split()], ''],
        ['port-return', 'Access', 'Guide', 'Which port repaired the pair?',
         'How faithfully can the old work return when the address is hidden?',
         'Test the two overlap ratios and optimize a decoder with a fixed two-way report.',
         'Uniform ports with the specified Pauli disturbance.',
         link('Guide/Access.md','Compare three tests'),
         ["access-visit","writer-angle"] + [observer + x for x in
             'Refill.report_optimum Refill.measurement Refill.optimum_fidelity Refill.optimum Refill.ratios'.split()], ''],
        ['writer-angle', 'Access', 'Guide', 'Four visits to undo the writer',
         'How much of the old work survives a missing middle contact?',
         'Square the shared writer and compare the negative projector spaces.',
         'The radius concerns the final eigenvalues of the writer at equality.',
         link('Guide/Access.md','Inspect the omission test'),
         ["access-visit","port-return"] + [observer + x for x in
             'WriterOmission.minimum_arc WriterOmission.repeated WriterOmission.four_visits'.split()], ''],
        ['parity-path', 'Access', 'Guide', 'One traveler on a grid of signs',
         'How can all the readings look independent if three neighboring signs predict the fourth?',
         'Fix every square parity and count boundary assignments compatible with the route.',
         'A fixed monotone crossing and a conditionally uniform boundary.',
         link('Guide/Frontier.md','Try the three by three grid'),
         ["sweep"] + [observer + x for x in
             'RenewalParity.fair_mixture RenewalParity.encode_bijective RenewalParity.field_card RenewalParity.path_bijective RenewalParity.mirror_weight'.split()], ''],
        ['first-fault', 'Memory', 'Guide', 'Waiting for the first fault',
         'Can a coherent register ignore a pulse history until a reset actually occurs?',
         'Compare two histories in the same binary measurement and bound the dimension by the Gram matrix.',
         'Joint privacy on the span in use at each date. Only the first replacement is tested.',
         link('Guide/FirstFault.md','Follow the two histories'),
         ['learner-gate','late-report'] + [observer + x for x in ('FirstRows.Supports.dimension',
             'FirstRows.Supports.perfect','FirstRows.Date.select','FirstRows.Private.plane',
             'FirstCorner.price','FirstCorner.sharp','FirstRows.Service.choose','FirstPacking.golden')], ''],
        ['late-report', 'Memory', 'Guide', 'Which report can arrive late?',
         'Why can the second deadline cost more than the first?',
         'Use opposite guesses while both stations can pay. Protect the one with no remaining allowance.',
         'Deterministic binary stations, isolated common misses, no correctness feedback.',
         link('Guide/FirstFault.md','Compare the calendars'),
         ['first-fault','probe-scale'] + [observer + 'Deadline.' + x for x in ('asymmetric',
             'unknown','three','tight','fresh_unknown','needs_late','three_fresh','reuse','separation')], ''],
        ['probe-scale', 'Memory', 'Guide', 'When to probe a changing law',
         'How does a missing square root affect the price of a switch?',
         'Count errors over every possible probe position and charge each detection to a distinct change.',
         'The path is fixed independently of the uniform probes. The probe costs half an expected error.',
         link('Guide/FirstFault.md','Check the schedule'),
         ['late-report','learner-gate'] + [observer + 'ProbeScale.' + x for x in ('cutoff',
             'uniform','seed','update','reserve_step','run_rate')], ''],
        ['occupied', 'Memory', 'Guide', 'When the last cell is full',
         'Can a courier carry a bit and return a register that is already entangled?',
         'Use one unitary in two separate trials. A perfect bit caps recovery at one quarter.',
         'The old register is maximally mixed locally. The readout and recovery are alternative trials.',
         link('Guide/Occupied.md','Compare the two trials'),
         ['pairings','learner-gate'] + [observer + x for x in ('Transfer.optimum','Transfer.odd_miss',
             'Transfer.Spectator.boundary','PartnerChange.selector','Transfer.tradeoff')], ''],
        ['formation-read', 'Memory', 'Guide', 'What can two survivors prove?',
         'Can two bound bodies prove exactly one was bound before the exchange?',
         'Count spin sectors and optimize the joint frequency of true reports for each reporting rate.',
         'Balanced ideal arms and equal incident flux. Both answers of the measurement must be PPT.',
         link('Guide/Occupied.md','Inspect the spin experiment'),
         ['occupied','supply'] + [observer + 'FormationExchange.' + x for x in ('paired','joint_read',
             'Comparison.maximum','ResourcePair.optimum','ResourcePair.decision','ResourcePair.approximate')], ''],
        ['memory-switch', 'Memory', 'Guide', 'Which past does the switch read?',
         'One extra position for an outside job changes how strongly two lags agree.',
         'Count microscopic contact states and flip a component to compute the distant signal.',
         'The graph is finite with free switches. A choice of infinite-volume phase requires another argument.',
         link('Guide/Contacts.md','Count the latch positions'),
         ['occupied','formation-read'] + [observer + x for x in ('MemorySwitch.threshold','MemorySwitch.connection',
             'MemorySwitch.signal','MemorySwitch.reversal','PersistenceGradient.separation')], ''],
        ['learner-gate', 'Memory', 'Guide', 'The fourth visit',
         'Can a quantum writer plan four visits in advance if it can afford one mistake?',
         'Force the possible exposed words, then match each occupied line of the attaining gate to a tape address.',
         'Two orthogonal reset laws, exact clean service and private erasure. The generator may be nonlocal.',
         link('Guide/Repair.md','Follow the two runs'),
         ['noise','repair'] + [observer + x for x in ('LearnerBlocks.minimum','CollisionSchedule.calendar',
             'LearnerGate.physical_count','LearnerGate.Spectrum.realization','QuantumDate.same_next')], ''],
        ['noise', 'Memory', 'Guide', 'Three operations can be necessary',
         'Every antipodal pair can lose distance. How long a sequence contracts every pair at once?',
         'Follow the subspaces preserved by all words of a given length.',
         'The three-step bound uses affine qubit maps with a finite Kraus representation.',
         link('Guide/Repair.md','Noise and repair'),
         ['pairings','repair','disk','learner-gate'] + [observer + x for x in ('NoiseWord.three_qubit',
             'NoiseWord.Example.shortest_contraction','ResetRank.one_order','Scheduled.minimum')], ''],
        ['supply', 'Access', 'Guide', 'What has to be ready?',
         'Can a machine start with its order hidden in correlations with arrivals?',
         'Use the recovery estimate to control Hellinger loss, then average linear bounds before optimizing.',
         'Requires fidelity, spectral and entropy comparison hypotheses for the proposed channel.',
         link('Guide/Supply.md','Preparation and energy'),
         ['pairings','phase-return'] + [observer + x for x in ('Formation.Fidelity.formation',
             'Formation.no_linear_bound','MixedSource.grid_packing','ColdSupply.sine_rigidity')], ''],
        ['phase-return', 'Access', 'Guide', 'A launch can come back',
         'Why is the probability of no launch insufficient for a coherent machine?',
         'Give every visit to a marked input the same phase, then average the squared error over the register.',
         'The full run obeys an orthogonal split and the nominal branch uses sharp projections.',
         link('Guide/Repair.md','Coherent returns'),
         ['pairings','returns'] + [observer + x for x in ('MarkedReturn.accounting',
             'PhaseFilter.average','QuietBranch.balance','ColdTime.first_hit')], ''],
        ['clock', 'Records', 'Guide', 'The clock nobody asked for',
         'A machine has to give the same correct output on any one of 24 days. Why does it need room for at least 25 independent states?',
         'Project each state away from the span of the later ones.',
         'Four labels, the specified input geometry and exact service. The measurement of age may depend on the label.',
         clock_guide + link('Books/Clock.html','Run the experiment'),
         ['impact','returns','shutter','pace','q-age'] + [observer + x for x in (
             'ForcedClock.forced_clock','ForcedClock.width','ForcedClock.first_hit_obstruction',
             'ForcedClock.unread_loss','VirtualTest.record_cost','Retirement.geometric_attained')], ''],
        ['shutter', 'Records', 'Guide', 'When a missed route leaves a trace',
         'Four routes allow half transfer in the ideal construction. With any positive dephasing, zero wrong moves cap success at one quarter.',
         'Follow the failed branches as well as the accepted one.',
         'An orthogonal readout and a specified mixture of coherent and dephased signals.',
         link('Books/SUCCESSORS.md','Read the proof guide') + link('distinctions-lean/Distinctions/Observer/Shutter.lean','Lean source'),
         ['clock','successor'] + [observer + 'Shutter.'+x for x in ('mixed_zero_wrong_quarter',
             'missed_records_equal','dephased_wrong_lower','optimal_attains','small_noise_construction')], ''],
        ['successor', 'Access', 'Guide', 'What the next reader can demand',
         'Even a receiver with global access can be limited to a quarter on four routes. The obligation to preserve three readiness tests can be enough.',
         'Turn a probability promise into commutation and reconstruct the preceding test.',
         'Exact wrong exclusion, all inputs, a two-phase stroke, isolated routes and no common dark component.',
         link('Books/SUCCESSORS.md','Proof guide') + link('distinctions-lean/Distinctions/Observer/ProtectedReadout.lean','Lean source'),
         ['clock','shutter','forecast','q-dark-repair']+[observer+x for x in (
            'ProtectedReadout.protected_cap','PreservedTest.leakage_bound','PreservedTest.preserves_iff',
            'ThreeTests.previous','Successor.live_of_eventual','Successor.missed_zero')], ''],
        ['forecast','Records','Guide','What does a timing forecast have to remember?',
         'Given a separation witness on each pair of initial programs, N binary timing choices require at least 2 to the power N dimensions.',
         'Keep the complementary error probabilities in a two-sector inner product bound.',
         'The physical overlap factorization and pairwise witnesses are inputs to the theorem.',
         link('Books/SUCCESSORS.md','Worked example'),['successor',observer+'Forecast.binary_bound',
            observer+'Forecast.binary_schedules'],''],
        ['repair','Records','Guide','What a reliable handoff costs',
         'The selected route can supply one third of the probability. The reader succeeds half the time. As errors shrink, how long must another route take to recover?',
         'Collect the removed amplitudes, then alternate negative answers to two sharp questions.',
         'At least one route has a fixed chance of waiting a number of attempts proportional to one over the error budget. The proof uses three protected tests, or two tests with a delay and a condition on the local step.',
         link('Books/REPAIR.md','Proof guide'),['successor','clock','connections','q-dark-repair'] + [observer+x for x in (
             'ThreeRepair.service','RepairLaw.service','LocalRepair.survival_identity','Alternating.paired_bound',
             'Reflections.grouped','RepairTail.survival_lower','RepairFilter.inverse_upper')],''],
        ['connections','Access','Guide','What changes when one connection is reversed?',
         'Safety under one crossed miss and exact averaged service force three equal route weights. At positive leakage, checking every pair can miss a failure.',
         'Replace two orthogonal misses by their midpoint and preserve every contrast.',
         'Orthogonal leads, orthogonal slots, launch averages and an initially available set of at least three routes.',
         link('Books/CONNECTIONS.md','Worked counterexample'),['repair','shutter','tones']+[observer+x for x in (
             'RawPairs.killed','RawService.exact_limit','RawService.lower','RawScore.pair_tests_insufficient',
             'RawScore.gram_guarantee_iff')],''],
        ['tones','Access','Guide','Comparing two and three frequency probes',
         'Fundamental exchanges force geometric sign ratios up to one global reversal. Seven settings exactly isolate zero across six harmonics of either sign.',
         'Keep the phase reference and propagate the product identity even when one sign is absent.',
         'The comparison assumes independent sockets, active tones and a complex overlap. Pace equations are additional inputs.',
         link('Books/CONNECTIONS.md','Frequency example'),['pace','connections']+[observer+x for x in (
             'ToneExchange.detailed_balance_iff','ToneExchange.pure_of_pace_exchange','ToneExchange.two_tone_exchange_iff',
             'ToneExchange.seven_phase_filter','ToneExchange.seven_necessary')],''],
        ['q-dark-repair','Access','Open problem','Can a complete reader attain the inverse-error repair bound?',
         'A finite lower bound holds under two distinct sets of handoff assumptions.',
         'Prove the error certificates for all definite inputs and test the third protected question.',
         'The filter calculation alone does not certify the complete reader.',
         link('Books/REPAIR.md','Proof guide'),['repair',observer+'RepairFilter.inverse_upper'],''],
        ['pace', 'Access', 'Guide', 'Which change of pace is possible?',
         'A primitive cycle and two Fourier pairing rules select the first harmonic and linear positive-mode weights.',
         'Compare signs, then propagate along residue classes.',
         'The pairing equations are inputs. The zero mode is free.',
         clock_guide + link('distinctions-lean/Distinctions/Observer/Pace.lean','Lean source'),
         ['clock',observer+'Pace.primitive_rigidity',observer+'Pace.nonprimitive_example'], ''],
        ['q-age', 'Records', 'Open problem', 'Can one physical reader recover age without knowing the label?',
         'An orthonormal family exists for at least one fixed label.',
         'Look for a common measurement or separate the label-dependent measurements by a counterexample.',
         'Specify the required success probability and which equipment the reader can reach.',
         clock_guide, ['clock',observer+'AgeRecord.age_readout'], ''],
    ])
    for key, topic, title, path, pdf, lab, claim, method, limit, related in (
        ('contact','Memory','What One Bit Forces','Contact','What_One_Bit_Forces','Reaction',
         'Hide one site of a generic network. The perfect one-bit guarantee fails over an interval, yet a 100-site example allows 50 approximate label bits at a single read.',
         'Separate energy gaps and pack invariant subspaces.',
         'The one-contact theorem concerns a different test with hidden pulse timing.', ['s-three','ready','returns']),
        ('ready','Memory','The Cost of Returning Ready','Ready','The_Cost_of_Returning_Ready','Return',
         'A constant Hamiltonian can test for a common reducing sector.',
         'Use a cursor and controlled transitions.',
         'Requires unobserved cursor outputs and a specified apparatus.', ['recoil','s-return']),
        ('standard','Access','How an Observer Builds a Standard','Standard','How_an_Observer_Builds_a_Standard','Internal_Standard',
         'How can a fixed detector identify the changing signal?',
         'Recover a resolvent on an ellipse.',
         'Ideal first outward passage with stated spectral assumptions.', ['geometry','s-accounts','recoil']),
        ('recoil','Gravity','What the Clock Gives Back','Recoil','What_the_Clock_Gives_Back','Clock_Recoil',
         'Can a device return its live state yet drain its energy reserve?',
         'Track a phase-locked impulse around a closed excursion.',
         'The controller coupling and phase lock are supplied.', ['receipt-price','s-weight'])):
        base = 'Books/' + path + '/'
        cards.append([key,topic,'Paper',title,claim,method,limit,
                      link(base+pdf+'.pdf','Paper')+link(base+'README.md','Guide')
                      +link(base+lab+'_Lab.html','Offline lab'),related,''])

    def guide(name):
        with (ROOT/'Guide'/(name+'.csv')).open(encoding='utf-8') as source:
            return list(csv.DictReader(source))

    neighbors = defaultdict(list)
    for e in guide('Dependencies'):
        if 'p-'+e['to'] not in neighbors[e['from']]:
            neighbors[e['from']].append('p-'+e['to'])
    for p in guide('Papers'):
        chapter = Path(p['editable_source']).with_name('README.md').as_posix()
        cards.append(['p-'+p['id'], p['theme'], 'Paper', p['title'], 'Series '+p['id'],
                      '', p['outside_scope'], link(p['pdf'],'PDF')+link(chapter,'Reading guide')+link(p['editable_source'],'Source text')
                      +link(p['companion'],'Companion'), neighbors[p['id']], '',p['checked_scope']])
    for t in guide('Theorems'):
        file, line = t['source_file'], t['line']
        if t['source_name'] not in (ROOT/file).read_text().splitlines()[int(line)-1]:
            raise ValueError('Outdated theorem location in '+file)
        project = t['project']
        cards.append(['legacy-'+file+'-'+line, 'Planar' if project=='Planar/Lean' else 'Foundations',
                      'Lean result', t['source_name'], project+' · '+t['module'], '', '',
                      link(file, t['module']+' · line '+line,line), [], t['source_name']])

    # Include earlier definitions and fully qualified names without treating imports as uses.
    if __package__:
        from . import index_lean as lean
    else:
        import index_lean as lean
    old = {r[0]: r for r in cards if r[0].startswith("legacy-")}
    for project in ('Lean','Certified','Planar/Lean'):
        for file in sorted((ROOT/project).rglob('*.lean')):
            if file.name=='lakefile.lean' or any(k.startswith('.') for k in file.relative_to(ROOT).parts):
                continue
            path=file.relative_to(ROOT).as_posix()
            module=file.relative_to(ROOT/project).with_suffix('').as_posix().replace('/','.')
            _, ds=lean.scan(module,file.read_text())
            for d in ds:
                label = project+' · '+module
                uid='legacy-'+path+'-'+str(d.line)
                if d.kind in ('theorem','lemma'):
                    # Keep the short visible name. Index the full spelling in the search field.
                    row=old.pop(uid)
                    row[4]=label
                    row[9]=d.name
                else:
                    cards.append([uid, 'Planar' if project=='Planar/Lean' else 'Foundations',
                                  'Lean definition',d.name,label+' · '+d.kind,'','',
                                  link(path,'Source · line '+str(d.line),str(d.line)),[],d.name])
    if old:
        raise ValueError('Missing earlier proof '+next(iter(old)))

    # Use the generated headings so a repeated title always leads to the right chapter.
    data_dir=ROOT/'Reader/data'
    directory=json.loads((data_dir/'contents.js').read_text().removeprefix(
        'const catalogue=').removesuffix(', edition=Object.create(null);\n'))
    for name, label, key in [('What_a_World_Must_Remember','Chapter','monograph'),
                            ('How_the_Question_Changed','Episode','journey')]:
        file='Books/'+name+'.md'
        segment,book=directory[file]
        marker='edition['+json.dumps(file)+']='
        page=json.loads(next(line[len(marker):-1] for line in (data_dir/(segment+'.js')).read_text().split('\n')
                             if line.startswith(marker)))
        def clean(html):
            return ' '.join(unescape(re.sub(r'<[^>]*>','',html)).split())
        chapter=-1
        for heading in re.finditer(r'<h([12]) id="([^"]+)">(.*?)</h\1>(.*?)(?=<h[12] |\Z)',page,re.S):
            level,anchor,title,body=heading.groups()
            if level=='1':
                chapter+=1
            part=label+' '+str(chapter) if chapter else 'Prologue'
            url=file+'#'+anchor
            cards.append(['read-'+key+'-'+anchor, 'Books','Book passage',clean(title),book+' · '+part,
                         '', '',[[url,'Read this passage']],[], '', '', clean(body)])

    # Read the formalization questions from the same ledger as the CLI.
    # The first three words identify each question independently of its order.
    routes = {
        'What forces outgoing': ('orientation', 'EncounterEntropy.finite_comparison'),
        'Which spectral branches': ('sixteenth', 'Encounter.floor_of_zero'),
        'Which adjacent gates': ('visits', 'Encounter.one_layer'),
        'Can one encounter': ('sweep', 'Renewal.Sweep.cycle'),
        'Which adjacent jobs': ('sweep', 'Renewal.Sweep.every_cycle'),
        'What path attains': ('writer-angle', 'WriterOmission.minimum_arc'),
        'Can a single': ('pairings', 'MatchingRate.entropy_iff_span'),
        'Can a rotating': ('first-fault', 'FirstRows.Supports.dimension'),
        'Do three messages': ('late-report', 'Deadline.separation'),
        'Which randomness supplies': ('probe-scale', 'ProbeScale.run_rate'),
        'Which histories supply': ('noise', 'ResetRank.both_orders'),
        'What can an': ('occupied', 'Transfer.odd_miss'),
        'Which local circuit': ('formation-read', 'FormationExchange.ResourcePair.optimum'),
        'How faithfully does': ('formation-read', 'FormationExchange.paired'),
        'What selects a': ('memory-switch', 'MemorySwitch.signal'),
        'How much tape': ('learner-gate', 'LearnerGate.physical_count'),
        'Can the private': ('supply', 'Formation.Fidelity.formation'),
        'Do the last': ('phase-return', 'MarkedReturn.accounting'),
        'Which Gibbs contacts': ('supply', 'ColdTime.first_hit'),
    }
    section = (ROOT/'maps/PROBLEMS.md').read_text(encoding='utf-8').split(
        '## Open proof obligations for the observer models\n', 1)[1].split('\n## ', 1)[0]
    for title, method in re.findall(r'^- \*\*(.+?)\*\* (.+)$', section, re.M):
        guide, proof = routes.pop(' '.join(title.split()[:3]))
        cards.append(['gap-'+proof, 'Access', 'Open problem', title, '', method,
                      'Open in the formalization.', link('maps/PROBLEMS.md','Proof obligations'),
                      [guide, observer+proof], ''])
    if routes:
        raise ValueError('Missing observer questions '+str(sorted(routes)))

    methods = rows('lean/methods')
    selected = {(r['path'],r['line'],r['name']) for r in methods}
    for r in methods:
        group = r['path'].split('/')[2]
        cards.append(['m-'+r['name'], THEMES.get(group,group), 'Lean result', r['question'],
                      '',r['technique'],'',link(r['path'],group+' · line '+r['line'],r['line']),
                      [],r['name']])
    index = {r[0]:r for r in cards}
    if len(index) != len(cards):
        raise ValueError('Duplicate search key')
    for r in cards:
        for s in list(r[8]):
            if r[0] not in index[s][8]:
                index[s][8].append(r[0])

    # Store repeated file paths and namespaces only once. Retain exact source locations.
    groups = defaultdict(list)
    kinds = []
    if not selected <= {(r['path'],r['line'],r['name']) for r in decls}:
        raise ValueError('Regenerate the Lean maps before the browser.')
    for r in decls:
        if not (ROOT / r['path']).is_file() or not r['path'].startswith('distinctions-lean/Distinctions/'):
            raise ValueError(f"Invalid declaration source {r['path']}")
        if (r['path'],r['line'],r['name']) in selected:
            continue
        ns, _, local = r['name'].rpartition('.')
        path = r['path'].removeprefix('distinctions-lean/Distinctions/').removesuffix('.lean')
        key = [r['kind'],r['access']]
        if key not in kinds:
            kinds.append(key)
        groups[path,ns].append([local,int(r['line']),kinds.index(key)])
    # Encode proof references using the same order as the offline decoder.
    # Reading suggestions above are independent and have no role in this graph.
    proofs = json.loads((ROOT/'maps/lean/proofs.json').read_text())['theorems']
    names = [r['name'] for r in methods]
    names.extend((ns + '.' if ns else '') + local for (_, ns), members in groups.items()
                 for local, _, kind in members if kinds[kind][0] in ('theorem', 'lemma'))
    ids = {name: i for i,name in enumerate(names)}
    if ids.keys() != proofs.keys() or len(ids) != len(names):
        raise ValueError('Proof names and search entries disagree')
    edges = [[[ids[x] for x in proofs[n][kind]] for kind in ('direct','via_helpers')] for n in names]
    # The legacy ID repeats its first source location. Recover it before
    # building the browser's map so every existing link keeps its key.
    for card in cards:
        if card[0].startswith('legacy-') and card[0] == 'legacy-' + card[7][0][0].replace('#L', '-'):
            card[0] = 'legacy-'
    data = [cards, [[p,n,v] for (p,n),v in groups.items()], kinds, THEMES, edges, *page_index(systems)]
    payload = json.dumps(data,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')
    # Inline the common typography and search data so a detached copy can still search.
    style = (ROOT/'Reader/style.css').read_text(encoding='utf-8')
    page = PAGE.replace('STYLE_HERE',style).replace('DECL_COUNT',f'{len(decls):,}').replace('DATA_HERE',payload)
    script = page.split('<script>',1)[1].split('</script>',1)[0]
    digest = base64.b64encode(hashlib.sha256(script.encode('utf-8')).digest()).decode('ascii')
    return page.replace('SCRIPT_DIGEST',digest,1)


PAGE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="referrer" content="no-referrer">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'self' file: 'sha256-SCRIPT_DIGEST'; base-uri 'none'; form-action 'none'">
<title>Theorem finder | Distinctions</title>
<style>
STYLE_HERE
:root{--green:var(--sea);--rust:var(--terra);--line:var(--rule);--soft:var(--tone)}
.row,.trail,.meta,.sources{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
.mast [aria-current]{color:var(--sea);text-decoration:underline}
.intro{display:grid;grid-template-columns:1fr 1fr;align-items:center;gap:2rem;padding:clamp(2rem,4vw,3.8rem) 0}
.intro h1{font-size:clamp(2.9rem,5.7vw,5.35rem)}
.intro p{margin:0;font:clamp(1.15rem,1.6vw,1.4rem)/1.45 var(--serif);max-width:50ch}
.panel{background:#fffefb;border-block:1px solid var(--line);padding:18px 22px}
.search{display:flex;align-items:center;gap:12px;border-bottom:1px solid var(--line);padding-bottom:15px}
.lens{position:relative;display:block;width:19px;height:19px;border:2px solid var(--green);border-radius:50%;flex:none}
.lens:after{position:absolute;content:'';height:2px;width:10px;right:-7px;bottom:-4px;background:var(--green);transform:rotate(45deg)}
select,input,button{font:inherit;color:inherit;min-width:0}button{cursor:pointer;background:none;border:0;padding:4px 0}
.search input{flex:1;padding:4px 8px;font-size:20px;border:none;background:transparent}.search button{color:var(--green);font-weight:600;font-size:14px}
.grid{display:grid;grid-template-columns:repeat(3,1fr);gap:16px;padding-top:16px}
label{display:grid;gap:5px;color:var(--soft);font-weight:600;font-size:13px;min-width:0}
.grid input,select{width:100%;background:#fafbf9;border:1px solid var(--line);padding:9px;border-radius:5px;color:var(--ink);font-size:15px;font-weight:400}
:focus-visible{outline:3px solid #b45517;outline-offset:3px}
.trail{font-size:14px;margin:16px 0 24px;gap:8px}
.trail span{color:var(--soft);margin-right:5px}
.trail button,.pager button{border:1px solid #adbfb9;padding:6px 13px;border-radius:3px;color:var(--green)}
.trail button:hover,.pager button:hover{background:white}
.row{justify-content:space-between;border-top:1px solid var(--ink);padding:18px 0;scroll-margin-top:1rem}h2{font-size:clamp(1.75rem,3vw,2.3rem)}
#total{color:var(--soft);font-size:14px}
#results{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:1.1rem}
article{background:#fffefb;border:1px solid var(--line);border-radius:3px;padding:clamp(1rem,2vw,1.65rem);display:flex;flex-direction:column;min-width:0}
article h3{font-size:clamp(1.5rem,2vw,1.93rem);margin:13px 0 12px}
article h3+p:not(.detail){font:1.18rem/1.46 var(--serif)}
article.symbol h3+p{font:.94rem/1.4 var(--sans);color:var(--tone)}
#heading{max-width:100%;min-width:0}
.proofnav{display:flex;gap:8px;flex-wrap:wrap;border-top:1px solid var(--line);margin:12px 0 0;padding-top:12px}
.proofnav button,#back{font-size:14px;color:var(--green);font-weight:600;background:#edf5f1;border-radius:4px;padding:6px 10px}
.proofnav button:hover,#back:hover{color:white;background:var(--green)}
#results article.feature{background:var(--ink);color:white;border-color:var(--ink)}
.feature a,.feature .meta,.feature .detail,.feature .detail b,.feature summary,.feature button{color:#d1eae3}
.feature .sources{border-color:#597579}.feature .badge{background:#d7ebdf}
.feature .sources a:first-child{color:#ffcd99;font-weight:bold}
.feature button:hover{background:#205158;color:white}
.feature .proofnav button{background:#205158;color:white}
.feature .proofnav button:hover{background:#d1eae3;color:var(--ink)}
.feature code{color:#d1eae3}
#back{border:1px solid #acc9c0;margin:0 0 12px}
#total{margin-left:auto}
article p{margin:0 0 12px;overflow-wrap:anywhere}
.meta{color:var(--soft);font-size:12px;font-weight:600;gap:8px;overflow-wrap:anywhere}
.badge{background:var(--wash);color:var(--green);padding:4px 8px;border-radius:3px;letter-spacing:.06em;text-transform:uppercase;font-size:.71rem}
.paper{background:#eaf0f6;color:#2c4c6b}.open{background:#ffeddb;color:var(--rust)}
.detail{color:var(--soft);font-size:14px}.detail b{color:var(--ink);font-weight:600}
code,.symbol h3{font:14px/1.4 ui-monospace,monospace;color:var(--green);overflow-wrap:anywhere}
.symbol h3{font-size:17px}.sources{margin-top:auto;border-top:1px solid var(--line);padding-top:12px;font-size:14px}
details{margin-top:12px;font-size:14px}summary{cursor:pointer;color:var(--soft)}
details button{display:block;text-align:left;color:var(--green);overflow-wrap:anywhere;text-decoration:underline;text-underline-offset:3px;margin-top:4px}
.pager{display:flex;justify-content:center;align-items:center;gap:18px;margin:25px 0}
button:disabled{opacity:.42;cursor:default}
.notes{font-size:.94rem;color:var(--tone);max-width:83ch;margin-top:2.2rem}
.colophon{margin-top:2.1rem}
.search button:focus-visible,.trail button:focus-visible{outline-offset:2px}
details button{max-width:100%}
[hidden]{display:none!important}
@media(max-width:760px){.intro,.grid,#results{grid-template-columns:minmax(0,1fr)}.intro{gap:10px;padding:22px 0}.intro p{font-size:1.1rem}.panel,article{padding:16px}
.grid{gap:10px;padding-top:12px;grid-template-columns:1fr 1fr}.grid label:last-child{grid-column:1/-1}
.search input,.grid input,select{font-size:16px}
.trail button{font-size:13px;padding:5px 10px}.trail{margin:12px 0 16px}.row h2{font-size:23px}article h3{font-size:23px}.pager{font-size:14px}}
</style>
</head>
<body>
<a class="skip" href="#main">Skip to search</a>
<div class="frame">
<header>
<nav class="mast" aria-label="Collection"><a class="name" href="index.html">Distinctions</a>
<a href="index.html#books">Books</a><a data-reader href="Guide/README.md">Guide</a><a data-reader href="maps/PROBLEMS.md">Problems</a><a href="Explore.html" aria-current="page">Theorem finder</a></nav>
<div class="intro"><h1>Theorem finder</h1>
<p>Ask a question or search the papers, both books and four Lean projects by topic, technique or name. On a proof, <b>Uses</b> takes you to earlier results it cites. <b>Used by</b> shows which later proofs cite it.</p></div>
</header>
<main id="main" tabindex="-1">
<section class="panel" aria-label="Find a result">
<div class="search"><span class="lens"></span><input id="q" type="search" placeholder="How can a system repair itself?" aria-label="Search the collection" autocomplete="off"><button id="clear">Reset</button></div>
<div class="grid">
<label>Theme<select id="theme"><option value="">All themes</option></select></label>
<label>Evidence<select id="status"><option value="">All evidence</option></select></label>
<label>Technique<input id="tech" placeholder="e.g. entropy" list="techniques"><datalist id="techniques"></datalist></label>
</div>
</section>
<div class="trail"><span>Browse</span><button id="clockPath">The hidden clock</button><button id="nextReader">Successor tests</button><button data-q="memory geometry">Memory geometry</button><button data-q="repair">Repair</button><button data-q="four sizes">Four sizes</button><button data-s="Open problem">Open problems</button><button data-s="Lean result">Lean results</button></div>
<div class="row" id="top" tabindex="-1"><h2 id="heading">Reading paths</h2><span aria-live="polite" id="total"></span></div>
<button id="back" hidden>← Previous results</button>
<noscript>This local index needs JavaScript. Use the <a href="maps/lean/methods.tsv">Lean method catalogue</a> or the <a href="maps/systems.tsv">systems catalogue</a> instead.</noscript>
<section id="results" aria-label="Search results"></section>
<p id="empty" hidden>No results match these filters. Try a shorter term or reset the filters.</p>
<div class="pager" hidden><button id="prev">Previous</button><span id="page"></span><button id="next">Next</button></div>
<p class="notes">The finder ranks questions by shared words in titles, topics, summaries and pages of the Systems papers. <b>Result</b> opens the evidence for a summary. <b>Match</b> opens a page containing search terms.</p>
<p class="notes">The shared Lean project contains DECL_COUNT named declarations. The dependency lists cover its named proofs. <b>Via helpers</b> follows references through generated proofs. <b>Related entries</b> are reading suggestions. For full-text searches across the collection, use the <a data-reader href="Guide/Search.md">command-line finder</a>.</p>
</main>
<footer class="colophon"><span>Distinctions · Theorem finder</span><a href="index.html">Home</a><a data-reader href="maps/lean/README.md">Proof map</a><a data-reader href="Guide/Verification.md">Verify this copy</a><a data-reader href="AGENTS.md">For agents</a></footer></div>
<script src="Reader/data/contents.js"></script>
<script>
const [guided,groups,kinds,themes,edges,papers,postings]=DATA_HERE;
for (const row of guided) {
  if (row[0] === 'legacy-') row[0] += row[7][0][0].replace('#L','-');
}
// A detached copy still searches its embedded data and links to raw source files.
const room=typeof catalogue==='undefined'?null:catalogue;
function destination(path){
  const [file,anchor]=path.split('#');
  if(!room || !Object.hasOwn(room,file) || !/\.(md|lean)$/.test(file)) return path;
  return 'Read.html#'+file+(anchor?'!'+anchor:'');
}
for(const a of document.querySelectorAll('a[data-reader]')) a.href=destination(a.getAttribute('href'));
const $=id=>document.getElementById(id);
const q=$('q'), theme=$('theme'), status=$('status'), tech=$('tech');
const entries=new Map(guided.map(r=>[r[0],r]));
const first=['theory','impact','disk','lamp','clock','repair','s-rank','monograph','journey','shutter','m-Distinctions.Memory.Registration.bit_or_three','returns','contact','s-autonomy','geometry','receipt-price','s-accounts','m-Distinctions.FiniteProbInfo.Law.sufficient_iff','s-dark','q-dark',
             'f-factor','f-open-noise','s-listener','m-Distinctions.Response.response_rank_nullity'];
const all=[...first.map(k=>entries.get(k)).filter(Boolean),...guided.filter(r=>!first.includes(r[0]))];
const proofs=guided.filter(r=>r[0].startsWith('m-'));
for(const [path,ns,items] of groups){
  const group=path.split('/')[0];
  for(const [name,line,i] of items){
    const [kind,access]=kinds[i], file='distinctions-lean/Distinctions/'+path+'.lean';
    all.push(['',themes[group]||group,['theorem','lemma'].includes(kind)?'Lean result':'Lean definition',
      (ns?ns+'.':'')+name,access+' '+kind,'','',[[file+'#L'+line,path+' · line '+line]],[],'']);
    if(all.at(-1)[2]==='Lean result') proofs.push(all.at(-1));
  }
}
const graph=new Map(proofs.map((row,i)=>[row,{
  uses:edges[i][0].map(j=>proofs[j]), via:edges[i][1].map(j=>proofs[j]), users:[]
}]));
for(const [row,refs] of graph) for(const target of refs.uses) graph.get(target).users.push(row);
const symbol=row=>row[9]||row[3];
const historyStack=[];
function selectRows(rows,heading){
  historyStack.push({matches,page,heading:$('heading').textContent,values:[q,theme,status,tech].map(e=>e.value)});
  reset();
  matches=rows;
  $('heading').textContent=heading;
  show(true);
}
$('back').onclick=()=>{
  const last=historyStack.pop();
  if(!last) return;
  matches=last.matches;
  page=last.page;
  $('heading').textContent=last.heading;
  [q,theme,status,tech].forEach((e,i)=>e.value=last.values[i]);
  show(true);
};
function add(parent,tag,text,cls){
  const el=document.createElement(tag);
  if(cls) el.className=cls;
  if(text) el.textContent=text;
  parent.append(el);
  return el;
}
function options(node,values){
  for(const value of [...new Set(values)].sort()) add(node,'option',value).value=value;
}
options(theme,all.map(r=>r[1]));
options(status,all.map(r=>r[2]));
options($('techniques'),['entropy','permutation','kernel','calibration','rank','spectral','coupling','projection','quotient']
  .filter(s=>guided.some(r=>r[5].toLowerCase().includes(s))));
const norm=s=>s.normalize('NFKC').toLowerCase().replace(/[^\p{L}\p{N}]+/gu,' ').trim();
const ignore=new Set('what when why how is do does can a an the in of to for'.split(' '));
const words=s=>norm(s).split(' ').filter(w=>w&&!ignore.has(w));
// Relax word matching only on paper topics and the questions attached to them.
// Method filters and searches for Lean names keep their literal meaning.
const fillers=new Set('about am and are as at be by could did from has have if into its it may my or our should that their them there these they this through was were where which who will with would you'.split(' '));
const root=w=>w.length<5?w:w.replace(/isation$/,'ization').replace(/(?:ments?|ing|ed|s)$/,'').replace(/e$/,'');
const concepts=s=>new Set(words(s).filter(w=>!fillers.has(w)).map(root));
const topics=new Map(), sheet=[];
function addTopic(row,terms=''){
  topics.set(row,{phrases:terms.split(', ').map(norm), keywords:concepts(terms),
    title:concepts(row[3]), body:concepts(row.slice(4,7).join(' '))});
}
for(const [key,terms,count] of papers){
  const row=entries.get(key);
  addTopic(row,terms);
  for(let n=1;n<=count;n++) sheet.push([row,n]);
}
for(const row of guided) if(row[0]==='theory'||row[0].startsWith('q-')) addTopic(row);
function* pagesFor(term){
  if(!Object.hasOwn(postings,term)) return;
  let page=0, place=1;
  for(const ch of postings[term]){
    const digit=ch.charCodeAt(0)-48;
    page+=(digit%32)*place;
    if(digit<32){yield page;place=1}
    else place*=32;
  }
}
function discover(terms,exact){
  const wanted=concepts(exact), scores=new Map();
  if(!wanted.size) return scores;
  // Count each word once per page and give uncommon words more weight.
  const weights=new Map(), hits=new Map(), perPage=new Map(), best=new Map();
  const variants=new Map();
  for(const term of new Set(terms)){
    if(fillers.has(term)) continue;
    const key=root(term);
    if(!variants.has(key)) variants.set(key,new Set());
    for(const i of pagesFor(term)) variants.get(key).add(i);
  }
  for(const [key,pages] of variants){
    const weight=1+Math.log((1+sheet.length)/(1+pages.size));
    weights.set(key,weight);
    for(const i of pages){
      const [row]=sheet[i];
      if(!hits.has(row)) hits.set(row,new Set());
      hits.get(row).add(key);
      perPage.set(i,(perPage.get(i)||0)+weight);
    }
  }
  for(const [i,value] of perPage){
    const [row,n]=sheet[i], previous=best.get(row);
    if(!previous || value>previous.value || value===previous.value&&n<previous.n) best.set(row,{value,n});
  }
  for(const [row,fields] of topics){
    let score=0,possible=0,found=0;
    for(const word of wanted){
      const weight=weights.get(word);
      const quality=fields.title.has(word)||fields.keywords.has(word) ? 1 :
        fields.body.has(word) ? .7 : hits.get(row)?.has(word) ? .35 : 0;
      if(quality) found++;
      score+=quality*weight;
      possible+=weight;
    }
    // Long questions often contain conversational words absent from a paper.
    // Three distinct matches can suffice when at least one is a topic or title.
    const topical=[...wanted].some(w=>fields.title.has(w)||fields.keywords.has(w));
    if(found<Math.ceil(wanted.size*.55) && !(found>=3 && topical)) continue;
    // Exact names and curated reading routes still outrank approximate hits.
    const rank=fields.phrases.includes(exact)?68:52*score/possible+6*(best.get(row)?.value||0)/possible;
    scores.set(row,{rank,page:best.get(row)?.n});
  }
  return scores;
}
const hints={
  disk:'memory geometry registration reversible single qubit ball interval',
  lamp:'switches future tests lamp three messages',
  impact:'memory geometry registration reversible single qubit',
  's-rank':'rank parity 37 tables 64 65',
  repair:'repair inverse error two three tests handoff',
  clock:'clock age hidden timing',
  'm-Distinctions.Fifty.expected_prices':'parity rank 37 tables 64 65',
  'm-Distinctions.Observer.RepairLaw.service':'two tests inverse error repair delayed',
  'm-Distinctions.Observer.ThreeRepair.service':'three tests inverse error repair ordinary',
  'm-Distinctions.Memory.Registration.geometry':'memory geometry reversible ball orbit coverage',
  'm-Distinctions.Memory.Registration.bit_or_three':'memory geometry dimension interval or three dimensional ball',
  'm-Distinctions.Observer.RawService.exact_limit':'2/27 equal thirds crossed connections',
  'm-Distinctions.Observer.RawScore.gram_guarantee_iff':'1/16 leakage margin',
  'p-12b':'adaptive fixed panel 3,921,225 3921225 792'
};
const index=all.map(r=>[r,norm([r[1],r[2],r[3],r[4],r[5],r[6],r[7].flat().join(' '),r[9],r[10],r[11],hints[r[0]]].join(' ')),norm(r[5])]);
const size=10;
let matches=[], page=0, discoveries=new Map();
function card(r){
  const [id,topic,evidence,title,text,method,scope,links,related,name,part]=r;
  const article=add($('results'),'article','',id?'':'symbol');
  if(id==='disk' || (id==='clock' && q.value)) article.className='feature';
  const meta=add(article,'div','','meta');
  add(meta,'span',evidence,'badge '+(evidence==='Paper'?'paper':evidence==='Open problem'?'open':''));
  add(meta,'span',topic);
  add(article,'h3',title);
  if(text && text!=='-') add(article,'p',text);
  if(r[11] && q.value){
    const body=r[11], terms=words(q.value);
    const hit=terms.map(t=>body.toLowerCase().indexOf(t)).filter(i=>i>=0);
    const start=hit.length?Math.max(0,Math.min(...hit)-55):0;
    const end=Math.min(body.length,start+205);
    add(article,'p',(start?'…':'')+body.slice(start,end)+(end<body.length?'…':''),'detail');
  }
  for(const [label,value] of [[evidence==='Open problem'?'Approach':'Technique',method],[id.startsWith('p-')?'Beyond the Lean proof':'Scope',scope],['Lean coverage',part]]){
    if(value && value!=='-'){
      const p=add(article,'p','','detail');
      add(p,'b',label+'  ·  ');
      p.append(value);
    }
  }
  if(name && name!=='-' && name!==title) add(add(article,'p'),'code',name);
  const sources=add(article,'div','','sources');
  const hit=q.value&&discoveries.get(r)?.page;
  const target=links[0]?.[0]+'#page='+hit;
  const extra=hit&&!links.some(([path])=>path===target)?[[target,'Match · p. '+hit]]:[];
  for(const [path,label] of [...links,...extra]){
    const a=add(sources,'a',label);
    a.href=destination(path);
    a.title=path;
  }
  const ref=graph.get(r);
  if(ref && (ref.uses.length||ref.users.length||ref.via.length)){
    const bar=add(article,'div','','proofnav');
    for(const [label,rows] of [['Uses',ref.uses],['Used by',ref.users],['Via helpers',ref.via]]){
      if(!rows.length) continue;
      const b=add(bar,'button',label+' · '+rows.length);
      b.onclick=()=>selectRows(rows,label+' · '+symbol(r));
    }
  }
  if(related.length){
    const box=add(article,'details');
    add(box,'summary','Related entries ('+related.length+')');
    for(const key of related){
      const other=entries.get(key);
      add(box,'button',other[3]).onclick=()=>openEntry(other);
    }
  }
}
function openEntry(row){
  selectRows([row,...row[8].map(k=>entries.get(k))],'Selected entry and connections');
}
function show(move=false){
  $('back').hidden=!historyStack.length;
  const start=page*size, n=matches.length;
  $('results').replaceChildren();
  matches.slice(start,start+size).forEach(card);
  $('total').textContent=n?(start+1)+'–'+Math.min(start+size,n)+' of '+n.toLocaleString('en-US')+' entries':'0 entries';
  $('empty').hidden=!!n;
  document.querySelector('.pager').hidden=n<=size;
  $('page').textContent=(page+1)+' / '+Math.ceil(n/size);
  $('prev').disabled=!page;
  $('next').disabled=start+size>=n;
  if(move){$('top').focus({preventScroll:true});$('top').scrollIntoView()}
}
function search(){
  historyStack.length=0;
  const terms=words(q.value), methods=words(tech.value);
  const exact=norm(q.value);
  discoveries=discover(terms,exact);
  matches=index.filter(([r,text,method])=>
    (!theme.value||r[1]===theme.value)&&(!status.value||r[2]===status.value)&&
    (discoveries.has(r)||terms.every(w=>text.includes(w)))&&methods.every(w=>method.includes(w))).map(t=>t[0]);
  if(exact) {
    const stops={'memory':'disk','memory geometry':'disk','qubit':'disk','rank':'s-rank',
      'parity':'s-rank','repair':'repair','clock':'clock','lamp':'lamp','switch':'lamp'};
    const scored=matches.map(r=>{
      const title=norm(r[3]), name=r[2].startsWith('Lean')?norm(symbol(r)):'';
      const aliases=norm(hints[r[0]]||'');
      const score=title===exact || name===exact ? 100 :
        norm(r[2])===exact ? 98 :
        stops[exact]===r[0] ? 95 :
        name.endsWith(' '+exact) ? 80 :
        title.includes(exact) ? 60 :
        aliases.includes(exact) ? 50 :
        terms.length && terms.every(t=>aliases.includes(t)) ? 40 :
        name.includes(exact) ? 30 : 0;
      return [r,Math.max(score,discoveries.get(r)?.rank||0)];
    });
    matches=scored.sort((a,b)=>b[1]-a[1]).map(([r])=>r);
  }
  $('heading').textContent=[q,tech,theme,status].some(el=>el.value)?'Search results':'Reading paths';
  page=0;
  show();
}
function reset(){page=0; q.value=tech.value=theme.value=status.value=''}
for(const el of [q,tech,theme,status]) el.oninput=search;
$('clear').onclick=()=>{reset(); search(); q.focus()};
for(const b of document.querySelectorAll('.trail button')) b.onclick=()=>{
  reset();
  q.value=b.dataset.q||'';
  status.value=b.dataset.s||'';
  search();
};
$('clockPath').onclick=()=>openEntry(entries.get('clock'));
$('nextReader').onclick=()=>openEntry(entries.get('successor'));
$('prev').onclick=()=>{page--;show(true)};
$('next').onclick=()=>{page++;show(true)};
// Keep queries in this history entry so Back works in local files too.
const controls=[q,theme,status,tech];
const saved=globalThis.history?.state?.finder;
if(saved) controls.forEach((el,i)=>el.value=saved.values[i]);
else if(globalThis.location?.search) q.value=new URLSearchParams(location.search).get('q')||'';
search();
if(saved?.page>0 && saved.page*size<matches.length){page=saved.page;show()}
if(globalThis.history?.replaceState) document.addEventListener('click',event=>{
  if(!event.target.closest('a[href]')) return;
  const prior=historyStack[0];
  const finder={values:prior?.values??controls.map(el=>el.value),page:prior?.page??page};
  history.replaceState({...history.state,finder},'');
},true);
</script>
</body>
</html>
'''


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='Fail if Explore.html is stale.')
    args = parser.parse_args()
    content = build().encode('utf-8')
    if args.check:
        if not OUT.exists() or content != OUT.read_bytes():
            parser.error('Explore.html is out of date. Run python3 tools/explore.py.')
    else:
        OUT.write_bytes(content)
    print(f'{OUT.name} · {len(content):,} bytes')
