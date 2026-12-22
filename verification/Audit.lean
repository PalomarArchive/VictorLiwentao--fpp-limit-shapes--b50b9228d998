import Solution
import Lean.Util.CollectAxioms

#print axioms ProofAtlas.Checkpoints.radialMinimum
#print axioms ProofAtlas.Checkpoints.weakCompactness
#print axioms ProofAtlas.Checkpoints.passageMoment
#print axioms ProofAtlas.Checkpoints.upperTable
#print axioms ProofAtlas.Checkpoints.directional
#print axioms ProofAtlas.Checkpoints.lowerCertificate
#print axioms ProofAtlas.Checkpoints.interiorCertificate
#print axioms ProofAtlas.Checkpoints.subcritical
#print axioms ProofAtlas.Checkpoints.uniformGap
#print axioms ProofAtlas.Checkpoints.firstPassage
#print axioms ProofAtlas.Checkpoints.optimalMoment
#print axioms ProofAtlas.Checkpoints.sparseFamily
#print axioms ProofAtlas.Checkpoints.rationalTest
#print axioms ProofAtlas.Checkpoints.convergence
#print axioms ProofAtlas.Checkpoints.phaseThreshold
#print axioms ProofAtlas.Checkpoints.uniqueLimitShape
#print axioms ProofAtlas.Checkpoints.polarDistance
#print axioms ProofAtlas.Checkpoints.finiteBox
#print axioms ProofAtlas.Checkpoints.modulus
#print axioms ProofAtlas.Checkpoints.finiteLawContinuity
#print axioms ProofAtlas.Checkpoints.upperDimension
#print axioms ProofAtlas.Checkpoints.mirandaBox
#print axioms ProofAtlas.Checkpoints.diamondContact
#print axioms ProofAtlas.Checkpoints.nearAxis
#print axioms ProofAtlas.Checkpoints.commonBox
#print axioms ProofAtlas.Checkpoints.sharpDimension
#print axioms ProofAtlas.Checkpoints.simultaneousRadii
#print axioms ProofAtlas.Checkpoints.rectangleExcluded
#print axioms ProofAtlas.Checkpoints.finiteSeparation
#print axioms ProofAtlas.Checkpoints.rationalGaugeBox
#print axioms ProofAtlas.Checkpoints.radiusDimension
#print axioms ProofAtlas.Checkpoints.rationalRadiusBox
#print axioms ProofAtlas.Checkpoints.smoothAgreement
#print axioms ProofAtlas.Checkpoints.smoothPolynomials
#print axioms ProofAtlas.Checkpoints.radialSigns
#print axioms ProofAtlas.Checkpoints.finiteAgreement
#print axioms ProofAtlas.Checkpoints.infiniteSupport
#print axioms ProofAtlas.Checkpoints.threeGauges
#print axioms ProofAtlas.Checkpoints.levelOne
#print axioms ProofAtlas.Checkpoints.extendedMoment
#print axioms ProofAtlas.Checkpoints.recovery
#print axioms ProofAtlas.Checkpoints.polarEstimate
#print axioms ProofAtlas.Checkpoints.finiteDensity
#print axioms ProofAtlas.Checkpoints.almostSureAgreement
#print axioms ProofAtlas.Checkpoints.rationalMasses

-- Check all declarations by defining module, including private auxiliaries.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := env.header.moduleNames
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!
    if (`ProofAtlas).isPrefixOf mod || mod == `Solution || mod == `Challenge then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
  if count == 0 then throwError "Empty project audit"
  logInfo m!"Checked {count} project declarations"
