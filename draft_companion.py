"""Additional source checks outside Lean. Do not count a second match as a case."""
import io
import re
from zipfile import ZipFile

from lxml import etree
from PIL import Image, ImageChops
import pymupdf

from draft_read import compact, digest, require, sha, table

ORIGIN = 'https://www.moip.go.kr/ko/kpoBultnFileDown.do?'
# Direct attachments from the public historical notices.
def board(no, seq):
    return ORIGIN + f'ntatcSeq={no}&ntatcAtflSeq={seq}&sysCd=SCD02&aprchId=BUT0000045'


def hwpx(buf):
    # Only the text nodes of section XML are needed. No execution or extraction.
    with ZipFile(io.BytesIO(buf)) as z:
        names = sorted(k for k in z.namelist() if re.fullmatch(r'Contents/section\d+\.xml', k))
        require(names and sum(z.getinfo(k).file_size for k in names) < 24000000, 'HWPX sections')
        parser = etree.XMLParser(resolve_entities=False, no_network=True)
        return compact(''.join(''.join(etree.fromstring(z.read(k), parser).itertext()) for k in names))


def compare(s):
    rows = []
    # Distinct source-image identifiers. The ordinal is within the amendment,
    # not a PDF page number. Compare images without interpreting their language.
    for n, start, expected in [('245',63,['28974055','28974056']), ('273',9,['31294835','31294836'])]:
        s.revision('Pr',n)
        head, = [h for h in s.hist['Pr'][1] if '제'+n+'호,' in h.text_content()]
        paths = head.getnext().getnext().xpath('.//img/@src')[start-1:start+1]
        require(paths == ['/flDownload.do?flSeq='+k for k in expected], 'amendment image order')
        pair, binary = [], []
        for i, (path, k) in enumerate(zip(paths, expected, strict=True)):
            url = 'https://www.law.go.kr' + path
            b = s.get('amend/'+k+'.bin', url)
            with Image.open(io.BytesIO(b)) as im:
                require(im.format == 'GIF' and im.size == (643,929), 'source image layout')
                pair.append(im.convert('RGB'))
            binary.append(b)
            rows.append(('S08','개정문 그림',f'제{n}호 {start+i}번째 그림',k,sha(b),
                         sha(pair[-1].tobytes()),url))
        rect = ImageChops.difference(*pair).getbbox()
        if n == '245':
            require(binary[0] == binary[1] and rect is None, '245 bytes or pixels changed')
        else:
            require(rect == (54,917,575,929), '273 changed outside footer or no difference')

    url = board(16224, 2)
    buf = s.get('pdf/moip245.pdf', url)
    with pymupdf.open(stream=buf,filetype='pdf') as doc:
        require(len(doc) == 149 and '제41호서식' in compact(doc[67].get_text()), 'agency attachment')
        for page in range(73,78):
            text = compact(doc[page-1].get_text('text'))
            prefix = f'-{page}-'
            require(text.startswith(prefix), 'printed page number')
            body = text.removeprefix(prefix)
            require(s.pdf['71602459'][page-68] == body, f'PCT 2017 PDF {page}')
            rows.append(('S08','기관 개정령 PDF',f'제245호 {page}쪽','16224/2',sha(buf),digest(body),
                         url+f'#page={page}'))

    for k, seq, n, case, pattern in [
        ('19376',2,'2061','S03',r'제11호나목을다음과같이하고,같은쪽기재방법의제12호를삭제한다\.나\.부분디자인을출원하는경우에도【디자인의대상이되는물품】란에는「디자인보호법시행규칙」제38조제2항에따라특허청장이고시한물품의명칭'),
        ('19338',1,'474','S08',r'별지제41호서식BoxNo\.II,BoxNo\.IV및BOXNo\.IX를각각다음과같이한다\.'),
    ]:
        url = board(k,seq)
        b = s.get(f'amend/{k}-{seq}.hwpx', url)
        hits = re.findall(pattern, hwpx(b))
        require(len(hits) == 1, f'HWPX {k} target')
        if n == '2061':
            require(hits[0] in s.revision('Dr',n), 'HWPX vs revision')
        rows.append((case,'기관 개정자료 HWPX',f'제{n}호',k+'/'+str(seq),sha(b),digest(hits[0]),url))
    return table('case kind locator file sha256 contentSha256 url',rows)
