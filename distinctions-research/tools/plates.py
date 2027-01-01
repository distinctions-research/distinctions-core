"""Render the approved book plates from the two reading copies with PyMuPDF."""
from pathlib import Path
import fitz

ROOT = Path(__file__).resolve().parents[1]
# One-based page and vertical extent in PDF points. Recheck after repagination.
areas = {
    'What_a_World_Must_Remember': ('monograph', 93, [
        ('routes',5,83,359),('switch',6,191,275),('reserve',24,134,292),
        ('shape',30,424,516),('band',58,53,205),('orders',63,443,546),
        ('shift',70,266,377),('access',84,51,222),('returns',88,146,191)]),
    'How_the_Question_Changed': ('journey', 33, [
        ('fork',3,319,394),('twins',6,49,180),('timing',15,111,190)])}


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
