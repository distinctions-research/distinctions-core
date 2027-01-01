"""Build both books from Markdown using Pandoc, XeLaTeX and PyMuPDF."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

import fitz

ROOT = Path(__file__).resolve().parent
PARTS = [(1, 'I', 'Answers and actions'), (4, 'II', 'The reader inside the world'),
         (6, 'III', 'What a memory can be'), (9, 'IV', 'Between observers'),
         (11, 'V', 'When the geometry can change'),
         (14, 'VI', 'The reach of one bit')]
NAMES = ['What a World Must Remember', 'How the Question Changed']


def configure(text, journey):
    parts = re.split(r'(?m)^# ', text)[1:]
    figure = re.compile(r'^<!-- figure (\w+) -->$',re.M)
    base = (ROOT/'design.tex').read_text()
    if journey:
        base += '\\def\\journey{1}\n'
    base += '\\renewcommand{\\bookname}{'+NAMES[journey]+'}\n'
    base += '\\renewcommand{\\series}{'+('THE JOURNEY' if journey else 'MONOGRAPH')+'}\n'
    base += (ROOT/'jacket.tex').read_text()
    contents = [r'\opener{contents}{Contents}{READING GUIDE}{'+('JOURNEY' if journey else 'MONOGRAPH')+'}']
    body = []
    for i, chapter in enumerate(parts):
        title, copy = chapter.strip().split('\n',1)
        short = 'P' if not i else f'{i:02}'
        unit = 'PROLOGUE' if i==0 else ('EPISODE ' if journey else 'CHAPTER ')+short
        if not journey and i:
            _, numeral, part = max(x for x in PARTS if i >= x[0])
            group = numeral+'  /  '+part.upper()
            if i in [x[0] for x in PARTS]:
                contents.append(r'\topic{'+group+'}')
        elif journey:
            group='A RESEARCH HISTORY'
            topics = {1: 'I  /  OBJECTS AND COMPUTATIONS', 5: 'II  /  A LEARNER OF QUESTIONS',
                      9: 'III  /  A WORLD BETWEEN OBSERVERS', 12: 'IV  /  THE INSTRUMENT INSIDE THE WORLD'}
            if i in topics:
                contents.append(r'\topic{'+topics[i]+'}')
        else:
            group='THE ARGUMENT'
        contents.append(r'\tocitem{ch'+short+'}{'+short+'}{'+title+'}')
        body.append(r'\opener{ch'+short+'}{'+title+'}{'+unit+'}{'+group+'}\\begingroup')
        copy = figure.sub(lambda m: '\n\nCHART'+m[1].upper()+'XEND\n\n', copy)
        copy = copy.replace('## Evidence and further reading', 'EVIDENCEBREAK')
        copy = copy.replace('<!-- turn -->', 'FORCETURN')
        p = subprocess.run(['pandoc','-f','markdown-smart-implicit_figures-auto_identifiers',
                             '-t','latex','--wrap=none'],input=copy,text=True,
                             capture_output=True,check=True)
        s = p.stdout.replace('FORCETURN',r'\clearpage')
        s = re.sub(r'\\subsection\{([^\n]*)\}', lambda m: r'\subhead{'+m[1]+'}',s)
        s = s.replace('EVIDENCEBREAK',r'\evidence')
        s = re.sub(r'CHART([A-Z]+)XEND',lambda m:(ROOT/(m[1].lower()+'.tex')).read_text(),s)
        s = re.sub(r'\\texttt\{([^{}]+)\}',lambda m:r'\texttt{'+m[1].replace(r'\_',r'\_\allowbreak{}').replace('.',r'.\allowbreak{}')+'}',s)
        s = s.replace('}}\n\n\\begin{itemize}', '}}\n\\begin{itemize}')
        body.append(s.strip()+'\n\\par\\endgroup\n')
    if journey:
        contents.append(r'''\vspace{10pt}\noindent{\color{linecol}\rule{\linewidth}{.65pt}}\par
\vspace{3pt}\noindent{\sffamily\small The learning and physics investigations overlapped. Episode 10 returns to the first week to follow both. For the proofs in logical order, see \textit{What a World Must Remember}.}''')
    return base + '\n'.join(contents+body) + '\n\\end{document}\n'


def typeset(source, dest, journey):
    dest.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        tex = Path(tmp)/'book.tex'
        tex.write_text(configure(source.read_text(), journey))
        for turn in range(2):
            run = subprocess.run(['xelatex','-no-shell-escape','-interaction=nonstopmode',
                                  '-halt-on-error',tex.name], cwd=tmp,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise RuntimeError(run.stdout.decode(errors='replace')[-1500:])
        log = (Path(tmp)/'book.log').read_text(errors='replace')
        for msg in log.splitlines():
            if msg.startswith(('Overfull','Missing character:', 'LaTeX Warning:', 'Package hyperref Warning:')):
                print(msg)
        original = fitz.open(Path(tmp)/'book.pdf')
        book = fitz.open()
        book.insert_pdf(original,links=False,annots=False)
        book.set_toc(original.get_toc())
        output = dest/(source.stem+'.pdf')
        book.save(output, garbage=4, deflate=True, no_new_id=True)
        print(output.name,len(book),'pages,',len(book.get_toc()),'bookmarks')
        book.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path,help='A directory for the two reading copies')
    args = parser.parse_args()
    for i,name in enumerate(NAMES):
        typeset(ROOT/(name.replace(' ','_')+'.md'), args.out, bool(i))
