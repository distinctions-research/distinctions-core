// Exercise the generated search logic under Node without a browser or network.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const vm = require("node:vm");
const crypto = require("node:crypto");

class Element {
  constructor() {
    this.value = "";
    this.style = {};
    this.children = [];
  }
  append(child) { this.children.push(child); }
  replaceChildren() { this.children = []; }
  scrollIntoView() {}
  focus() {}
}

const html = fs.readFileSync(path.join(__dirname, "../Explore.html"), "utf8");
const elements = new Map();
function element(key) {
  if (!elements.has(key)) elements.set(key, new Element());
  return elements.get(key);
}
const document = {
  createElement: () => new Element(),
  getElementById: element,
  querySelector: element,
  querySelectorAll: () => [],
};
const ctx = vm.createContext({ document });
const run = (source) => vm.runInContext(source, ctx, { timeout: 10000 });
const finder=html.split("<script>")[1].split("</script>")[0];
const hash=crypto.createHash("sha256").update(finder).digest("base64");
assert(html.includes("script-src 'self' file: 'sha256-"+hash+"'"));
assert(html.includes('<script src="Reader/data/contents.js"></script>'));
assert(html.includes('href="index.html"'));
assert(!html.includes(String.raw`</button>\n<noscript>`));
run(finder);
assert.equal(run("destination('Guide/README.md')"),"Guide/README.md");
assert.equal(run("destination('example.lean#L12')"),"example.lean#L12");
const total = run("all.length");
assert(total > 4000);
assert.equal(run("matches[0][0]"), "theory");
assert.equal(run("matches[0][7][0][0]"), "THEORY.md");
assert.equal(run("matches[1][0]"), "impact");
assert.equal(run("matches.length"), total);
assert.equal(element("results").children.length, 10);
element("next").onclick();
assert.equal(run("page"), 1);
element("prev").onclick();
assert.equal(run("page"), 0);
function find(q, kind = "", method = "") {
  element("q").value = q;
  element("status").value = kind;
  element("tech").value = method;
  element("q").oninput();
  return run("matches.length");
}
// Every page in every Systems paper can be found without the reading room.
const systems=fs.readFileSync(path.join(__dirname,"../maps/systems.tsv"),"utf8")
  .trimEnd().split("\n").map(line=>line.split("\t"));
const fields=systems.shift();
assert.equal(run("papers.length"),systems.length);
assert(Buffer.byteLength(html)<=1900000);
const indexData=JSON.parse(run("JSON.stringify(papers.map(([id,terms,count])=>[id,terms,count,entries.get(id)[7]]))"));
for(const [i,row] of systems.entries()){
  const get=key=>row[fields.indexOf(key)];
  const [id,terms,count,links]=indexData[i];
  assert.equal(id,"s-"+get("id"));
  assert.equal(terms,get("terms"));
  const body=fs.readFileSync(path.join(__dirname,"..",get("text")),"utf8");
  assert.equal(count,body.match(/^\[\[page \d+\]\]$/gm).length);
  assert.deepEqual(links.slice(0,3).map(([p])=>p),[get("pdf"),get("pdf")+"#page="+get("page"),get("text")]);
}
assert(run("Object.keys(postings).every(k=>[...pagesFor(k)].every((n,i,ns)=>sheet[n] && (!i || n>ns[i-1])))"));
for(const [query,id] of [
  ["self-organization","s-formation"],
  ["system that repairs itself as parts are replaced","s-replacement"],
  ["Ship of Theseus","s-replacement"],
  ["which sensor wiring keeps a machine alive","s-autonomy"],
  ["random redraws","s-timing"]
]){
  assert(find(query)>0,query);
  assert.equal(run("matches[0][0]"),id,query);
}
const queries=fs.readFileSync(path.join(__dirname,"discovery.tsv"),"utf8")
  .trimEnd().split("\n").slice(1);
assert(queries.length>=20);
let first=0;
for(const item of queries){
  const [id,question]=item.split("\t");
  find(question);
  const ids=run("matches.slice(0,10).map(r=>r[0])");
  assert(ids.includes("s-"+id),question);
  if(ids[0]==="s-"+id) first++;
}
console.log(`Browser · ${queries.length} in first ten · ${first} first`);
assert(find("system that repairs itself as parts are replaced","Open problem")>0);
assert.equal(run("matches[0][0]"),"q-replacement");
assert.equal(run("matches[0][7][0][0]"),"Systems/What_Must_Survive_Replacement.pdf#page=24");
// An interior word absent from the summaries exercises the page index alone.
assert(find("percolation","Paper")>0);
assert.equal(run("matches[0][0]"),"s-replacement");
const sources=element("results").children[0].children.find(e=>e.className==="sources");
assert(sources.children.some(a=>a.href==="Systems/What_Must_Survive_Replacement.pdf#page=21"));
assert.equal(find("percolation","Paper","nonexistentmethod"),0);
assert.equal(find("constructorzz999"),0);
for (const name of ["Distinctions.Observer.Inverse.two_times", "ben_av_conjecture_3_3",
                    "attainable_closed", "Distinctions.Blind.order_iff"]) {
  assert(find(name, "Lean result") >= 1, name);
  assert.equal(run("matches[0][9] === "+JSON.stringify(name)+" || matches[0][3] === "+JSON.stringify(name)),true,name);
}
for (const [id, title, proof, ...sources] of [
  ["ring-size", "How small a world can reproduce the recording", "RallyTwin.reversible", "Guide/RingSize.md", "Labs/Twin.html"],
  ["two-routes", "Why half an exchange", "RallyCarriers.fair_side", "Guide/TwoRoutes.md", "Labs/Carriers_Lab.html"],
  ["bounded-test", "A failure somewhere in the whole box", "RallyFormation.formation", "Guide/BoundedTests.md", "Labs/Two_Directions_Lab.html"],
  ["crossing-trails", "Why do the same two bodies meet again", "RallyGas.Trail.return_law", "Guide/Recontact.md"],
  ["lost-marks", "When a repaired pair loses its advantage", "Lost.Gas.reversal", "Guide/Travelers.md"],
  ["working-pair", "When the reader disappears", "RallyTransfer.successor_posterior", "Guide/Successor.md"],
  ["paid-population", "The delivery that trains the next reader", "Recruit.MixedSites.billion", "Guide/Recruitment.md", "Reader/population.html"],
  ["turnover", "Has every occupant been replaced", "Recruit.MixedSites.all_replaced", "Guide/Turnover.md"],
  ["places", "How a place begins", "Places.Weight.projected_pair", "Guide/Places.md"],
  ["slots", "When does a place keep a sign", "SustainSlot.Line.extraction_iff", "Guide/Slots.md"],
  ["record-price", "How much does trustworthy evidence cost", "SustainEcho.recover_noisy", "Guide/Evidence.md"],
  ["first-trip", "How often does a job make the trip", "WitnessTurn.Route.Trip.Cut.experiment", "Guide/Trip.md"],
  ["repeat-trip", "Who gets to see the next meeting", "Reunion.Fresh.access", "Guide/Reunion.md"],
  ["paired-pulses", "Choosing a route with paired pulses", "RoutePulse.Sixteen.impossible", "Guide/Pulse.md"],
  ["fourth-turn","Three turns force a fourth","WitnessTurn.Route.scale_law","Guide/FourthTurn.md"],
  ["four-questions","Four questions that force a fifth","Witness.Pair.four_questions","Guide/FourQuestions.md","Reader/bit.html"],
  ["resident","Who finishes an interrupted exchange","WitnessAccess.Resident.delivered_square","Guide/Resident.md"],
  ["disagreement","How long can a repaired pair stay quiet","WitnessRepair.Window.Cycle.minimum","Guide/Disagreement.md"],
  ["merger","Where can an isolated failure go","WitnessMerge.Shield.fixed","Guide/Merger.md"],
  ["recurrent-arrow","Can a short run reveal how the records were prepared","WitnessGas.Echo.Line.classify","Guide/RecurrentArrow.md"],
  ["fixation","Can neighbors agree more and more often without ever settling","WitnessFormation.Fixation.observers","Guide/Fixation.md"],
  ["shared-arrow","Can a common record pick","ReturnPath.opposing"],
  ["echoes","When a signal returns too soon","ReturnEcho.minimum_packets"],
  ["return-view","How far away is the answer","ReturnErase.direct"],
  ["home-ring","When does a record come home","ReturnHome.Orbit.sharp"],
  ["reusable","Can two records do another job","ReturnRoom.Mask.forty_eight"],
  ["seven-gates","Who gets the qubit","ReturnCarrier.seven"],
  ["orientation","Which end supplied the memory","EncounterRecoil.balanced"],
  ["visits","What does the sixth visit buy","Encounter.disk"],
  ["sixteenth","Why one sixteenth stays ready","Encounter.four_return"],
  ["carried","Who carries the angular record","EncounterAngular.least"],
  ["loan","Can two busy neighbors lend","EncounterLoan.classify"],
  ["partners","When the partners change","EncounterPartner.cartesian"],
  ["sweep","Five chances to meet","Renewal.Sweep.every_cycle"],
  ["access-visit","Borrow a register and give it back","AccessVisit.criterion"],
  ["port-return","Which port repaired the pair","Refill.report_optimum"],
  ["writer-angle","Four visits to undo the writer","WriterOmission.minimum_arc"],
  ["parity-path","One traveler on a grid of signs","RenewalParity.fair_mixture"],
  ["first-fault","Waiting for the first fault","FirstRows.Supports.dimension"],
  ["late-report","Which report can arrive late","Deadline.unknown"],
  ["probe-scale","When to probe a changing law","ProbeScale.run_rate"],
  ["occupied","When the last cell is full","Transfer.optimum"],
  ["formation-read","What can two survivors prove","FormationExchange.ResourcePair.optimum"],
  ["memory-switch","Which past does the switch read","MemorySwitch.signal"],
  ["learner-gate","The fourth visit","LearnerBlocks.minimum"],
  ["sharing-gate","One arrival and two readers","ServiceGate.age_gate"],
  ["pairings","Who has the other half","MatchingRate.entropy_iff_span"],
  ["noise","Three operations can be necessary","NoiseWord.three_qubit"],
  ["phase-return","A launch can come back","MarkedReturn.accounting"],
  ["repair","What a reliable handoff costs","ThreeRepair.service"],
  ["connections","one connection is reversed","RawService.lower"],
  ["tones","three frequency probes","ToneExchange.detailed_balance_iff"],
]) {
  assert.equal(find(title,"Guide"),1);
  assert.equal(run("matches[0][0]"),id);
  if (sources.length) {
    assert.deepEqual(Array.from(run("matches[0][7].map(link=>link[0])")),sources,id);
  }
  const key="m-Distinctions.Observer."+proof;
  assert(run("matches[0][8].includes("+JSON.stringify(key)+")"));
  assert(find("Distinctions.Observer."+proof,"Lean result")>=1);
}
const shared=fs.readFileSync(path.join(__dirname,"../maps/lean/declarations.tsv"),"utf8")
  .trimEnd().split("\n").slice(1).map(line=>line.split("\t")[1]);
const named=shared.filter(kind=>["theorem","lemma"].includes(kind)).length;
// The three earlier projects contribute 551 named proofs and 275 other declarations.
assert.equal(run("proofs.length+guided.filter(r=>r[0].startsWith('legacy-') && r[2]==='Lean result').length"),named+551);
assert.equal(run("all.filter(r=>r[2]==='Lean definition').length"),shared.length-named+275);
assert.equal(run("all.filter(r=>r[2]==='Book passage').length"),204);
for (const [query,book,anchor] of [
  ["a question reach", "What_a_World_Must_Remember", "how-far-can-a-question-reach"],
  ["what the old contacts can hold", "What_a_World_Must_Remember", "what-the-old-contacts-can-hold"],
  ["Before there was an object", "How_the_Question_Changed", "before-there-was-an-object"],
  ["Who chooses the questions", "How_the_Question_Changed", "who-chooses-the-questions"],
  ["Sixty accepted commands", "How_the_Question_Changed", "sixty-accepted-commands"],
  ["How far apart are two answers", "How_the_Question_Changed", "how-far-apart-are-two-answers"],
  ["How sure do we want to be", "How_the_Question_Changed", "how-sure-do-we-want-to-be"],
  ["The fourth book", "How_the_Question_Changed", "the-fourth-book"],
  ["the ring that passed while standing still", "How_the_Question_Changed", "the-ring-that-passed-while-standing-still"],
  ["the cost of asking again", "How_the_Question_Changed", "the-cost-of-asking-again"]
]) {
  assert(find(query, "Book passage") > 0, query);
  assert.equal(run("matches[0][7][0][0]"),"Books/"+book+".md#"+anchor,query);
}
assert(find("Distinctions.Observers.future_coarsest","Lean result"));
assert(find("Distinctions.Observers.Retains","Lean definition"));
assert(find("one machine responds four times","Book passage"));
assert.equal(run("matches[0][7][0][0]"),"Books/What_a_World_Must_Remember.md#two-machines-with-one-past");
assert(find("possible interactions", "Paper") > 0);
assert(find("why the results matter", "Guide") === 1);
assert(find("what one bit forces", "Paper") >= 1);
assert(find("Distinctions.Observer.Receiver.matched_receiver", "Lean result") >= 1);
assert(find("the cost of returning ready", "Paper") >= 1);
assert(find("returning record", "Guide") >= 1);
assert(find("how the question changed", "Guide") > 0);
assert(find("what a world must remember", "Guide") > 0);
assert(find("cost of measuring geometry", "Paper") > 0);
assert(find("curvature", "Working argument") > 0);
assert(find("reader", "Open problem") > 0);
assert.equal(find("both reset orders", "Open problem"), 1);
assert(run("matches[0][8].includes('m-Distinctions.Observer.ResetRank.both_orders')"));
assert(find("", "", "spectral") > 0);
assert.equal(find("emptyresultzz999"), 0);
assert.equal(element("empty").hidden, false);
element("clear").onclick();
assert.equal(run("matches.length"), total);
assert(run("guided.every(r=>r[8].every(k=>entries.get(k)[8].includes(r[0])))"));
const related = element("results").children[0].children.at(-1);
related.children[1].onclick();
assert.equal(element("heading").textContent, "Selected entry and connections");
assert(run("matches.length > 1 && matches.length < all.length"));
element("back").onclick();
assert.equal(run("matches.length"),total);
element("clockPath").onclick();
assert.equal(run("matches[0][0]"),"clock");
assert.equal(element("back").hidden,false);
element("back").onclick();

// Check all three lists for every named proof, including the reverse graph.
const source = JSON.parse(fs.readFileSync(path.join(__dirname,"../maps/lean/proofs.json"),"utf8")).theorems;
const reverse = new Map(Object.keys(source).map(k=>[k,[]]));
for (const [k,v] of Object.entries(source)) for(const name of v.direct) reverse.get(name).push(k);
const rendered = JSON.parse(run("JSON.stringify(proofs.map(r=>[symbol(r),...['uses','via','users'].map(k=>graph.get(r)[k].map(symbol))]))"));
assert.equal(rendered.length,reverse.size);
for(const [name,uses,via,users] of rendered){
  assert.deepEqual(uses,source[name].direct,name);
  assert.deepEqual(via,source[name].via_helpers,name);
  assert.deepEqual(users.sort(),reverse.get(name).sort(),name);
}
const target="Distinctions.Observer.ForcedClock.first_hit_obstruction";
assert(find(target,"Lean result"));
function follow(label) {
  const top=element("results").children[0];
  const buttons=top.children.find(x=>x.className==="proofnav").children;
  buttons.find(x=>x.textContent.startsWith(label+" ·")).onclick();
}
follow("Uses");
assert.equal(run("matches.length"),2);
assert(run("matches.map(symbol).some(x=>x.endsWith('.all_ages'))"));
follow("Used by");
assert(run("matches.map(symbol).includes('"+target+"')"));
element("back").onclick();
element("back").onclick();
assert.equal(element("q").value,target);
assert.equal(element("status").value,"Lean result");
assert.equal(element("back").hidden,true);
console.log("Checked",total,"entries and all dependency lists for",rendered.length,"proofs.");

// Exercise the landing-page query and the local reading room in a second window.
const contents=fs.readFileSync(path.join(__dirname,"../Reader/data/contents.js"),"utf8");
const home=fs.readFileSync(path.join(__dirname,"../index.html"),"utf8");
assert(home.includes('action="Explore.html"') && home.includes('name="q"'));
const guide=new Element();
guide.getAttribute=key=>key==="href"?"Guide/README.md":null;
const linked=new Map();
function item(key) {
  if(!linked.has(key)) linked.set(key,new Element());
  return linked.get(key);
}
const linkedDocument={
  createElement:()=>new Element(), getElementById:item, querySelector:item,
  querySelectorAll:selector=>selector==="a[data-reader]"?[guide]:[]
};
const landing=vm.createContext({ document:linkedDocument, URLSearchParams,
  location:{search:"?q=ThreeRepair%2Eservice&other=ignored"} });
const evaluate=source=>vm.runInContext(source,landing,{timeout:10000});
evaluate(contents);
evaluate(finder);
assert.equal(guide.href,"Read.html#Guide/README.md");
assert.equal(item("q").value,"ThreeRepair.service");
assert.equal(item("heading").textContent,"Search results");
assert.equal(evaluate("symbol(matches[0])"),"Distinctions.Observer.ThreeRepair.service");
function leadLink(){
  const first=item("results").children[0];
  return first.children.find(e=>e.className==="sources").children[0].href;
}
assert.equal(leadLink(),"Read.html#distinctions-lean/Distinctions/Observer/ThreeRepair.lean!L110");
assert.equal(evaluate("destination('Books/README.md#chapter')"),"Read.html#Books/README.md!chapter");
assert.equal(evaluate("destination('Books/Clock.html')"),"Books/Clock.html");
assert.equal(evaluate("destination('file.pdf#page=7')"),"file.pdf#page=7");
assert.equal(evaluate("destination('absent.md#chapter')"),"absent.md#chapter");
assert(evaluate("all.every(r=>r[7].every(([p])=>!p.includes('.lean#L') || destination(p).startsWith('Read.html#') && destination(p).includes('!L')))"));
assert(evaluate("Object.keys(hints).every(k=>entries.has(k))"));
for(const [query,id,path] of [
  ["memory","disk","Guide/Memory.md"],
  ["repair","repair","Books/REPAIR.md"],
  ["parity","s-rank","Systems/What_Rank_Misses.pdf"],
  ["lamp","lamp","Guide/Lamp.md"]
]){
  item("q").value=query;
  item("q").oninput();
  assert.equal(evaluate("matches[0][0]"),id);
  const href=evaluate("destination("+JSON.stringify(path)+")");
  assert.equal(leadLink(),href);
}
assert(evaluate("all.every(r=>r[7].every(([p])=>!Object.hasOwn(catalogue,p.split('#')[0])||destination(p)==='Read.html#'+p.replace('#','!')))"));
item("q").value="memory geometry";
item("q").oninput();
assert(evaluate("matches.some(r=>symbol(r)==='Distinctions.Memory.Registration.geometry')"));
item("q").value="What a World Must Remember";
item("q").oninput();
assert.equal(leadLink(),"Read.html#Books/What_a_World_Must_Remember.md");
item("q").value="three tests";
item("status").value="Lean result";
item("q").oninput();
assert(evaluate("matches.slice(0,5).some(r=>symbol(r)==='Distinctions.Observer.ThreeRepair.service')"));
item("clear").onclick();
assert.equal(item("q").value,"");
assert.equal(evaluate("matches.length"),total);
console.log("Checked the landing query, source links, reading room and standalone fallback.");

// Exercise the clock page in isolation. Compare the formula with a direct
// sum of the geometric masses at ages d, 2d, ... including the q=0 case.
const lab=fs.readFileSync(path.join(__dirname,"../Books/Clock.html"),"utf8");
const labCtx=vm.createContext({document});
vm.runInContext(lab.split("<script>")[1].split("</script>")[0],labCtx,{timeout:5000});
const model=vm.runInContext("experiment",labCtx);
for(let d=1;d<=12;d++) for(let pc=0;pc<=99;pc++){
  const q=pc/100;
  let direct=0;
  for(let n=d;n<=4800;n+=d) direct+=(1-q)*q**(n-1);
  for(let p=3;p<=16;p++){
    const r=model(p,d,q);
    const angle=Math.asin(Math.sqrt((p-1)/(2*p)))-Math.asin(1/Math.sqrt(p));
    assert(Math.abs(r.base-Math.sin(angle)**2)<1e-14);
    assert(Math.abs(r.factor-direct)<1e-13);
    assert(Math.abs(r.loss-direct*r.base)<1e-13);
  }
}
for(const [p,d,q] of [[3,1,0],[4,3,75],[16,12,99],[4,2,0]]){
  element("p").value=p; element("d").value=d; element("q").value=q;
  element("q").oninput();
  assert.equal(element("chart").children.length,24);
  assert.equal(element("chart").children.filter(b=>b.className==="bar hit").length,Math.floor(24/d));
  assert(!element("loss").textContent.includes("NaN"));
}
element("reset").onclick();
assert.equal(element("p").value,4);
assert.equal(element("phases").textContent,4);
console.log("Clock experiment passed all 16,800 control combinations and four rendered cases.");
