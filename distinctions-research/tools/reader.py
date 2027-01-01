"""Build the local reading room. Pandoc renders math, Graphviz draws proof routes."""
from pathlib import Path
from urllib.parse import unquote
from html import escape, unescape
import argparse, json, posixpath, re, subprocess, textwrap, struct

root = Path(__file__).resolve().parents[1]
out = root/'Reader'
books = {'Books/What_a_World_Must_Remember.md':'What a World Must Remember',
         'Books/How_the_Question_Changed.md':'How the Question Changed'}
plates = {
    'possibilities':'The even triples are 000, 011, 101 and 110. A solid mark means yes. Any two columns contain all four possible pairs.',
    'windows':'Two sets of nine rows and eight windows. On the left each row lights a longer prefix. On the right each row after the blank row lights just one window. Window five splits the rows five to four and eight to one.',
    'lessons':'Rows A to E are 000000, 000001, 000010, 000011 and 111100 in both tables. F, G, H are 110000, 101000, 100100 on the left and 001100, 010100, 011000 on the right. Each pair of rows has the same distance in both tables.',
    'routes':'The first three chapters lead to two kinds of memory problem. Signal speed and clock order meet again in the open question of a common law in Chapter 13.',
    'switch':'Flip the first switch. The settings 00 and 10 exchange places. Both 01 and 11 keep the lamp on throughout.',
    'fork':'Both histories begin with 4, 4. The sequence 1, 1, 0 loses the order. Supply a third 4 and the learner chooses 2, 6 to finish it.',
    'reserve':'Mean lifetime on a logarithmic scale. At capacity twelve the tracking policy lasts 1,594,295 encounters on average. The reserve-only policy lasts 443.',
    'shape':'An interval, a disk and a square each have an opposite pair. Counting two messages alone cannot distinguish these shapes.',
    'band':'Group velocity starts at 5/8, exceeds 7/8 and then drops to zero. A test at zero momentum misses the fastest packets.',
    'orders':'The expected extra slots for no link, one link, a fork and a chain are 1, 2/3, 4/3 and 2 respectively. Reversing every arrow leaves the cost unchanged.',
    'returns':'Both histories pass through the same first three positions. Opposite signs at the third return send the difference out of the port.',
    'access':'The error bound rises as more labels share a 100-qubit box. With 50 classical bits the error bound is below 1.43 times ten to the power −12.',
    'twins':'Balanced accuracy with intact and relabelled experience. At lesson 16 the scores are 82.43% and 52.44%. At lesson 128 both are 95.18%.',
    'timing':'Target accuracy is 51.06% without search, 94.50% with early search, 58.46% with late search and 94.50% with both.',
    'shift':'The endpoint counts after four fair choices are 1, 4, 6, 4, 1. Starting one step ahead shifts all five bars one place.'}


def diagram(text):
    """The distribution uses directed edges with optional text on nodes and edges."""
    labels, edges = {}, []
    node = r'(\w+)(?:\["([^"]+)"\])?'
    for line in text.strip().splitlines()[1:]:
        if not line.strip():
            continue
        dotted = "-.->" in line
        line=line.replace("-.->","-->")
        m = re.fullmatch(node+r'\s*-->\s*(?:\|([^|]+)\|\s*)?'+node,line.strip())
        if not m:
            raise ValueError(line)
        a,x,t,b,y=m.groups()
        if x: labels[a]=x
        if y: labels[b]=y
        edges.append((a,b,(t or '').strip('"'),dotted))
    dot=['digraph flow { bgcolor="transparent"; ranksep=.37; nodesep=.18;',
         'node [shape=box style="rounded,filled" fontname="Liberation Sans" fontsize=12 fontcolor="#12323a" color="#90bab4" fillcolor="#eaf4ef" margin=".15,.1"];',
         'edge [color="#116c68" arrowsize=.62 fontname="Liberation Sans" fontsize=10 fontcolor="#873916"];']
    for k,v in labels.items():
        dot.append(k+' [label='+json.dumps(textwrap.fill(v,26))+'];')
    transcript=[]
    for a,b,t,dotted in edges:
        dot.append(a+' -> '+b+' ['+('style=dashed ' if dotted else '')+'label='+json.dumps(t)+'];')
        transcript.append(escape(('Open · ' if dotted else '')+labels.get(a,a)+(' ('+t+')' if t else '')+' → '+labels.get(b,b)))
    graph=subprocess.run(['dot','-Tsvg'],input='\n'.join(dot+['}']),text=True,capture_output=True,check=True).stdout
    svg=re.sub(r'<svg [^>]*?viewBox=',r'<svg role="img" aria-label="Diagram with a text equivalent below" viewBox=',graph[graph.index('<svg '):],flags=re.S)
    svg=re.sub(r'<!--.*?-->','',svg,flags=re.S)
    svg=re.sub(r' xmlns(?::xlink)?="[^"]+"','',svg)
    svg=re.sub(r' id="(?:graph|node|edge)[0-9]+"','',svg)
    return '<figure class="map"><div class="diagram" tabindex="0" role="region" aria-label="Diagram">'+svg+'</div><details><summary>Read the connections as text</summary><ul><li>'+'</li><li>'.join(transcript)+'</li></ul></details></figure>'


def guides():
    for p in sorted(root.rglob('*.md')):
        k=p.relative_to(root).as_posix()
        if any(part.startswith('.') or part=='__pycache__' for part in p.relative_to(root).parts):
            continue
        if (p.name=='README.md' or k in books or '/' not in k or k.startswith(('Guide/','maps/','distinctions-lean/','research/','Theorems/')) or
                (k.startswith('Books/') and k.count('/')==1)):
            yield k


def render(k,docs):
    source=(root/k).read_text().replace(r'\rm fail',r'\mathrm{fail}').replace(r'\rm F',r'\mathrm{F}').replace(r'\rm old',r'\mathrm{old}')
    blocks=[]
    def block(content):
        blocks.append(content)
        return '\n\nPLATE'+str(len(blocks))+'END\n\n'
    def fig(m):
        key=m[1]
        cap=escape(plates[key])
        w,h=struct.unpack('>II',(out/(key+'.png')).read_bytes()[16:24])
        return block(f'<figure><a href="../Reader/{key}.png"><img src="Reader/{key}.png" alt="Enlarge diagram" width="{w}" height="{h}" loading="lazy"></a><figcaption>{cap}</figcaption></figure>')
    source=re.sub(r'<!-- figure (\w+) -->',fig,source).replace('<!-- turn -->','')
    source=re.sub(r'(?ms)^(~~~|\x60{3})mermaid\n(.*?)^\1[ \t]*$',lambda m:block(diagram(m[2])),source)
    # Raw HTML in a guide never becomes executable in the reader.
    proc=subprocess.run(['pandoc','-f','markdown-raw_html-raw_tex-smart+gfm_auto_identifiers',
                         '-t','html5','--mathml','--wrap=none','--no-highlight'],
                        text=True,input=source,capture_output=True,check=True)
    if proc.stderr:
        raise ValueError((k,proc.stderr[:300]))
    html=re.sub(r' xmlns="[^"]+/MathML"','',proc.stdout)
    def picture(m):
        f=posixpath.normpath(posixpath.join(posixpath.dirname(k),unquote(unescape(m[1]))))
        if f.startswith('../') or not (root/f).is_file():
            raise ValueError((k,m[1]))
        return '<img src="'+escape(f,quote=True)+'"'
    html=re.sub(r'<img src="([^"]+)"',picture,html)
    for i,part in enumerate(blocks,1):
        marker=f'<p>PLATE{i}END</p>'
        assert marker in html,(k,i)
        html=html.replace(marker,part)
    def loc(m):
        path,_,a=unquote(unescape(m[2])).partition('#')
        f=posixpath.normpath(posixpath.join(posixpath.dirname(k),path)) if path else k
        if f.startswith('../') or not (root/f).exists():
            raise ValueError((k,m[2]))
        if f in docs:
            f='#'+f+('!'+a if a else '')
        elif a: f+='#'+a
        return '<a href="'+escape(f,quote=True)+'"'
    html=re.sub(r'<a (href)="([^"]+)"',loc,html)
    html=html.replace('<table','<div class="wide" tabindex="0" role="region" aria-label="Table"><table').replace('</table>','</table></div>')
    title=books.get(k) or re.sub('<[^>]*>','',re.search(r'<h1.*?>(.*?)</h1>',html).group(1))
    return unescape(title),html


def encode(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':')).replace('<',r'\u003c')


def build(check):
    dest=out/'data'
    dest.mkdir(exist_ok=True)
    pages=list(guides())
    lean=sorted(p.relative_to(root).as_posix() for p in root.rglob('*.lean')
                if all(not part.startswith('.') for part in p.relative_to(root).parts))
    docs=set(pages+lean)
    index={}
    expected={}
    for part,files in [('text',pages),('proof',lean)]:
        js=''
        group=1
        for k in files:
            title,content=render(k,docs) if part=='text' else (Path(k).name,(root/k).read_text())
            line='edition['+encode(k)+']='+encode(content)+';\n'
            if js and len((js+line).encode())>305000:
                expected[part+str(group)]=js
                group+=1
                js=''
            index[k]=[part+str(group),title]
            js+=line
        expected[part+str(group)]=js
    expected['contents']='const catalogue='+encode(index)+', edition=Object.create(null);\n'
    for key,string in expected.items():
        p=dest/(key+'.js')
        if check:
            if not p.exists() or p.read_text()!=string:
                raise SystemExit('Stale '+p.name)
        else: p.write_text(string)
    for p in dest.glob('*.js'):
        if p.stem not in expected:
            if check: raise SystemExit('Unexpected '+p.name)
            if re.fullmatch('(text|proof)[0-9]+',p.stem):p.unlink()
    print(f'{len(pages)} books and guides, {len(lean)} Lean files, {len(plates)} figures')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    build(parser.parse_args().check)
