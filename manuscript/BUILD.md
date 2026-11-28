# Manuscript build

From this directory run `tectonic --keep-logs main.tex`. A normal LaTeX installation with the packages named in main.tex can also be used. The bibliography is an inline thebibliography environment, reproduced in bibliography.tex for reference; BibTeX is not needed. The only external figure path is the supplied ../figures/academic_figure.pdf, and checker-status.tex is supplied locally.

TeX and normal public font/package downloads are external dependencies. Tectonic may report two underfull bibliography-line warnings; these do not indicate missing content. The release is a Preliminary finding and has not undergone independent human academic peer review.

After a TeX rebuild, run `python scripts/sanitize_document_metadata.py` from the repository root. This removes machine-time metadata/document IDs and rewrites only document metadata; it verifies extracted page text and content-stream bytes are unchanged. Do not commit generated logs or SyncTeX files.
