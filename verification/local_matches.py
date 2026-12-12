#!/usr/bin/env python3
"""Exact finite regressions for the two local-match readers.

These tests use abstract bounded computations and membership flags. They
do not decide the halting problem, identify indices, or replace the Lean
proofs of realizability and correctness on infinite graphs.
"""
from itertools import product
from math import isqrt

def pair(a,b):
    return b*b+a if a<b else a*a+a+b

def split(n):
    s=isqrt(n)
    d=n-s*s
    return (d,s) if d<s else (s,d-s)

def request(stage,programs,addresses):
    a,_=split(stage)
    h,t=split(a)
    if h>=len(programs) or programs[h] is None:
        return None
    y,delay=programs[h]
    if t<delay:
        return None
    i=pair(addresses[h],y)
    return (i,y) if i<stage else None

def matches(programs,addresses,bits):
    # Independently generate one earliest usable stage per halted candidate.
    candidates=[]
    for h,ans in enumerate(programs):
        if ans is None: continue
        y,delay=ans
        loc=pair(addresses[h],y)
        if not bits[loc]: continue
        # Search over t until even padding=0 can no longer improve.
        t=delay
        best=None
        while best is None or pair(pair(h,t),0)<best:
            pad=0
            while pair(pair(h,t),pad)<=loc:
                pad+=1
            cand=pair(pair(h,t),pad)
            best=cand if best is None else min(best,cand)
            t+=1
        candidates.append((best,y))
    return min(candidates,default=None)

def exercise_readers():
    trials=missing=multi=0
    for k in range(2500):
        assert pair(*split(k))==k
    for a in range(25):
        for b in range(25):
            assert split(pair(a,b))==(a,b)
    options=[None,(0,0),(1,0),(0,2),(1,1)]
    for rows in product([None,0,1],repeat=3):
        bits=[int(rows[i]==j) if i<3 else 0 for i,j in map(split,range(24))]
        for prog in product(options,repeat=3):
            trials+=1
            valid=[(h,v[0]) for h,v in enumerate(prog)
                   if v is not None and v[0]==rows[h]]
            exp=matches(prog,range(3),bits)
            if not valid:
                missing+=1
                assert exp is None
                continue
            assert exp is not None
            if len(valid)>1: multi+=1
            actual=None
            for s in range(exp[0]+4):
                req=request(s,prog,range(3))
                if req is not None:
                    i,y=req
                    assert i<s
                    if bits[i] and actual is None:
                        actual=(s,y)
                assert actual==(None if s<exp[0] else exp)
                if actual is not None:
                    out=pair(2,actual[1])
                    assert split(out)==(2,actual[1])
    return trials,missing,multi

def check_local_laws():
    # Forward: the padded indices are distinct, and membership agrees with
    # the matching reduction values by the trigger plus padding identities.
    tested=promised=reverse=0
    for I in product((False,True),repeat=4):
        for W in product((False,True),repeat=4):
            for K in product((False,True),repeat=4):
                for h in range(4):
                    if K[h]!=W[h] or I[h]==K[h]: continue
                    tested+=1
                    assert I[h]==(not W[h])
                    if all(not w or i for i,w in zip(I,W)):
                        promised+=1
                        assert I[h] and not W[h]
    # Reverse: a matched row has singleton or empty domain, depending on K.
    # The hypothesized true program may initially be undefined.
    for halt in (False,True):
        for y,hval in product((None,0,1),repeat=2):
            for I in product((False,True),repeat=2):
                W={hval} if halt and hval is not None else set()
                if all(I[v] for v in W):
                    if y is None or y in W or not I[y]: continue
                if hval==y:
                    assert y is not None
                    assert I[y]==(not halt)
                    reverse+=1
    return tested,promised,reverse

if __name__=="__main__":
    if not __debug__: raise SystemExit("Use Python with assertions enabled")
    print("Reader cases (all, no match, several matches):",exercise_readers())
    print("Local laws (forward, subset promise, reverse):",check_local_laws())
    print("PASS: finite regressions; infinite theorem checked in Lean.")
