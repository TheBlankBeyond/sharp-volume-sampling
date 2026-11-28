"""Brand metadata for this release's known PDFs without changing page contents.

Run after figure/TeX regeneration. Requires the pinned requirements-docs.txt.
No network access, arbitrary shell commands or external input paths are used.
"""
from pathlib import Path
import hashlib,json,os,tempfile
from pypdf import PdfReader,PdfWriter
from pypdf.generic import NameObject
ROOT=Path(__file__).resolve().parents[1]
titles={
 'manuscript/main.pdf':'A sharp volume-sampling comparison for the best column pair under worst orientation in real dimension four',
 'figures/academic_figure.pdf':'The Price of Choosing Two: scientific comparison and positive gap',
 'figures/public_discovery_graphic.pdf':'The Price of Choosing Two: discovery graphic',
}
results=[]
def contents(reader):return [hashlib.sha256(page.get_contents().get_data()).hexdigest() for page in reader.pages]
for relative,title in titles.items():
 path=ROOT/relative
 if not path.exists():continue
 reader=PdfReader(path);before=contents(reader);text=[page.extract_text() for page in reader.pages]
 assert not reader.is_encrypted and not list(reader.attachments) and not reader.get_fields()
 writer=PdfWriter();writer.clone_document_from_reader(reader);writer.metadata=None
 writer.root_object.pop(NameObject('/Metadata'),None)
 writer.add_metadata({'/Author':'The Blank Beyond','/Title':title,'/Subject':'Preliminary mathematical finding; real dimension four, two-column selection','/Creator':'The Blank Beyond','/Producer':'The Blank Beyond publication tools (pypdf)'})
 # Unencrypted PDFs do not need a persistent document identifier.
 writer._file_identifiers=None
 writer.compress_identical_objects(remove_duplicates=False,remove_unreferenced=True)
 fd,name=tempfile.mkstemp(prefix='metadata-',suffix='.pdf.tmp',dir=path.parent);os.close(fd)
 temp=Path(name)
 with temp.open('wb') as stream:writer.write(stream)
 check=PdfReader(temp)
 assert contents(check)==before and [page.extract_text() for page in check.pages]==text,'PDF page data changed'
 assert not check.trailer.get('/ID')
 assert not any(k in check.metadata for k in ['/CreationDate','/ModDate'])
 os.replace(temp,path)
 results.append(dict(path=relative,pages=len(check.pages),page_content_sha256=before,page_contents_unchanged=True,page_text_unchanged=True,brand_author=True,creation_modification_dates_removed=True,document_identifier_removed=True))
out=ROOT/'data/document-metadata-check.json';out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(dict(status='PASS',results=results,scope='Document metadata only; mathematical page streams and extracted text preserved'),indent=2)+'\n',encoding='utf-8')
print('PASS: anonymous brand metadata; unchanged contents for',len(results),'PDFs')
