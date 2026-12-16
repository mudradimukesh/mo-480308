"""Build the single-file Left to Solve statement mo-480308.lean (and Single.lean for local compilation)."""
mods=["SetLang","SetLangModel","Models","Analytical","Constructible","Sharps","Woodin","Statements"]
imports=set(); body=[]
for m in mods:
    s=open(m+'.lean').read()
    for l in s.splitlines():
        if l.startswith('import Mathlib'): imports.add(l.strip())
    s='\n'.join(l for l in s.splitlines() if not l.startswith('import '))
    s=s.replace('namespace SetLang','namespace OMA.S_mo_480308').replace('end SetLang','end OMA.S_mo_480308').replace('SetLang.','OMA.S_mo_480308.')
    body.append(s)
hdr=open('header.txt').read()
main='''
namespace OMA.S_mo_480308

/-- Part 2 of MathOverflow 480308: if every real has a sharp, is every real `r` with `0# ∉ L[r]` Δ¹₃ in some
transitive model of `ZFC + V = L[0#]` (with `0#` as computed in that model)? -/
theorem main : Part2.{0} := by
  sorry

end OMA.S_mo_480308
'''
open('Single.lean','w').write('\n'.join(sorted(imports))+'\n'+hdr+'\n'.join(body)+main)
open('mo-480308.lean','w').write('import Mathlib\n'+hdr+'\n'.join(body)+main)
