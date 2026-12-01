#!/bin/sh
# Launch the global cover in NJ parallel restartable jobs; logs in out/job_*.log
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
NJ=${NJ:-6}
mkdir -p out
i=0
while [ $i -lt $NJ ]; do
  "$PY" cover.py $i $NJ >> out/job_$i.log 2>&1 &
  i=$((i+1))
done
wait
echo ALLDONE
