"""Render the approved book plates from the two reading copies with PyMuPDF."""
from pathlib import Path
import fitz

ROOT = Path(__file__).resolve().parents[1]
# One-based page and vertical extent in PDF points. Recheck after repagination.
areas = {
    'What_a_World_Must_Remember': ('monograph', 97, [
        ('routes',5,79,355),('switch',6,217,301),('reserve',25,327,485),
        ('shape',32,396,488),('band',60,49,201),('orders',65,434,537),
        ('shift',72,213,324),('access',85,122,285),('returns',90,159,204)]),
    'How_the_Question_Changed': ('journey', 49, [
        ('possibilities',3,435,511),('windows',6,281,400),('twins',11,45,176),
        ('fork',19,355,430),('timing',25,109,188),('lessons',31,116,261)])}


def main():
    dest = ROOT / 'Reader'
    dest.mkdir(exist_ok=True)
    for name,(slug,count,plates) in areas.items():
        with fitz.open(ROOT / 'Books' / (name+'.pdf')) as book:
            assert len(book)==count
            book[0].get_pixmap(matrix=fitz.Matrix(1.6,1.6)).save(dest/(slug+'.png'))
            for key,page,top,bottom in plates:
                region = fitz.Rect(54,top,461,bottom)
                book[page-1].get_pixmap(clip=region, matrix=fitz.Matrix(3,3)).save(dest/(key+'.png'))


if __name__=='__main__':
    main()
