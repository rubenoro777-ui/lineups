PDF.js 4.10.38 (legacy build), Apache License 2.0, see LICENSE.
Source: npm package pdfjs-dist@4.10.38, files legacy/build/pdf.min.mjs and legacy/build/pdf.worker.min.mjs (renamed .js so any host serves them as JavaScript).
Loaded only when someone imports a PDF (Import old games on the History page). Runs in a module worker from this site; the CSP needs no change.
sha256 pdf.min.js        44ec6f011027ee77791386b66c14876a5fc29e20bf0433c07c6726fff7212b72
sha256 pdf.worker.min.js bd88805178a26c729db8c0107a5b630cb900ec070f4d8c7529a3e45530afd41d
To update: npm i pdfjs-dist@<version> in a scratch folder, copy the two files over, update this note, rerun node build-site.js.
