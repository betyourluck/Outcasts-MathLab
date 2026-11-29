#!/bin/sh
# re-runs the quick scripts from this directory; the outputs go to rerun/ and are compared with the stored logs
mkdir -p rerun
python check171-173-quick.py 1 > rerun/check171-173-quick-s1.log 2>&1
python check171-173-quick.py 2 > rerun/check171-173-quick-s2.log 2>&1
python check171-173-quick.py 3 > rerun/check171-173-quick-s3.log 2>&1
python check171-173-extra.py > rerun/check171-173-extra.log 2>&1
python check173-salez-sets.py > rerun/check173-salez-sets.log 2>&1
python check173-bfs.py 118801 174241 945697201 > rerun/check173-bfs.log 2>&1
python check176-cover.py 012 > rerun/check176-cover.log 2>&1
python check176-norm.py > rerun/check176-norm.log 2>&1
python verify_certificates.py > rerun/verify_certificates.log 2>&1
python check175-quick.py ABCDF > rerun/check175-quick-abcdf.log 2>&1
python check175-quick.py E > rerun/check175-quick-e.log 2>&1
echo done > rerun/DONE
