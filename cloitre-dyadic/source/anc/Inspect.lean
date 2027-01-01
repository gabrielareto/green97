import Proof
open Lean
#print OMA.S_oeis_a000170.a
#check @OMA.disproof
#print axioms OMA.disproof
#print axioms Cloitre.disproof
#print axioms Cloitre.sharp_surplus
#print axioms Cloitre.referenceLift
#print axioms Cloitre.entropyUpper
#print axioms Cloitre.local_incompatible
#print axioms Terminal.Path.uniformPermanent
#check @Cloitre.spikes
#check @Cloitre.entropyFinite
#check @Cloitre.sharp_surplus
#check @Cloitre.positive6
#check @Cloitre.duplication
#check @Cloitre.lower_count
#check @Cloitre.local_incompatible
#check @Terminal.Path.uniformPermanent
#print Cloitre.Small
#print Cloitre.Lift
#print Cloitre.reference
#print Cloitre.gap
#print Cloitre.correction
#print Cloitre.U
#print Cloitre.u
#print Cloitre.size
#print OMA.S_oeis_a000170.Strong

partial def walkProof (env : Environment) (idx : ModuleIdx) (nm : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains nm || env.getModuleIdxFor? nm != some idx then return seen
  let some decl := env.find? nm | return seen
  let mut out := seen.insert nm
  for d in decl.getUsedConstantsAsSet do
    out := walkProof env idx d out
  return out

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? ``OMA.disproof | throwError "missing"
  for n in [``OMA.disproof, ``Cloitre.sharp_surplus, ``Cloitre.entropyUpper] do
    let used := walkProof env idx n {}
    for d in used do
      if let some (.thmInfo info) := env.find? d then
        if !info.name.isInternal then
          logInfo m!"DEP {n} {info.name}"
