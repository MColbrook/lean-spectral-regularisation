module

public import SpectralRegularisation.Implementation.RootBatchReferenceCertifiedPairOperandsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentFullPairBlockWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPairBlockAccuracyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1900000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
def blockState (a:MachineState) (i j:ℕ):=momentColumnState (momentBetaState a j) i
def blockLabels (a:MachineState) (z:ℕ):ℕ:=⌊a.memory (a.indices 190482+z)⌋₊
def blockPositions (a:MachineState) (z:ℕ):ℕ:=⌊a.memory (a.indices 192404+blockLabels a z)⌋₊
def blockFWords (a:MachineState) (i z:ℕ):ℂ:=NLAPolynomialDegree.readComplex a.memory
  (fineMomentFeatureBase a+2*(z*a.indices 192408+i)) 0
def blockXWords (a:MachineState) (j z:ℕ):ℂ:=NLAPolynomialDegree.readComplex a.memory
  (coarseMomentProductBase (momentBetaState a j)+2*blockPositions a z) 0

theorem named_block_ports {a:MachineState}{k q h j g l F P width rows inv labels len alpha beta:ℕ}
    (ports:PairOperandPorts a k q h j g l (a.indices 192406) (a.indices 192405) F P width rows inv labels len):
    PairOperandPorts (blockState a alpha beta) k q h j g l alpha beta F P width rows inv labels len:=by
  rcases ports with ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16⟩
  exact ⟨p1,p2,p3,p4,p5,p6,rfl,rfl,p9,p10,p11,p12,p13,p14,p15,p16⟩

theorem canonical_block_words {a:MachineState}{alpha beta n:ℕ}{u v:ℕ→ℂ}{labels pos:ℕ→ℕ}
    (given:PairMomentOperands (blockState a alpha beta) n u v labels pos)
    (safe:PairMomentSourceSafe (blockState a alpha beta) n labels pos):
    (∀z,z<n → blockLabels a z=labels z ∧ blockPositions a z=pos z ∧ blockFWords a alpha z=u z ∧ blockXWords a beta z=v z) ∧
    PairMomentOperands (blockState a alpha beta) n (blockFWords a alpha) (blockXWords a beta) (blockLabels a) (blockPositions a) ∧
    PairMomentSourceSafe (blockState a alpha beta) n (blockLabels a) (blockPositions a):=by
  let b:=blockState a alpha beta
  have low(z:ℕ)(hz:z<n):blockLabels a z=labels z:=by
    have eq:a.memory (a.indices 190482+z)=(labels z:ℝ):=by
      simpa [blockState,momentColumnState,momentBetaState,Function.update_apply] using given.labelWords z hz
    simp [blockLabels,eq]
  have get(z:ℕ)(hz:z<n):blockPositions a z=pos z:=by
    have eq:a.memory (a.indices 192404+labels z)=(pos z:ℝ):=by
      simpa [blockState,momentColumnState,momentBetaState,Function.update_apply] using given.mapWords z hz
    simp [blockPositions,low z hz,eq]
  have uu(z:ℕ)(hz:z<n):blockFWords a alpha z=u z:=by
    simpa [blockFWords,blockState,momentColumnState,momentBetaState,fineMomentFeatureBase,Function.update_apply] using given.featureWords z hz
  have vv(z:ℕ)(hz:z<n):blockXWords a beta z=v z:=by
    simpa [blockXWords,get z hz,blockState,momentColumnState,momentBetaState,coarseMomentProductBase,coarseMomentFeatureId,Function.update_apply] using given.productWords z hz
  refine ⟨fun z hz=>⟨low z hz,get z hz,uu z hz,vv z hz⟩,?_,?_⟩
  · refine ⟨given.count,given.labelSpan,?_,given.featureSpan,?_,?_,?_,?_,?_⟩
    · intro z hz;rw [low z hz];exact given.mapSpan z hz
    · intro z hz;rw [get z hz];exact given.productSpan z hz
    · intro z hz;rw [low z hz];exact given.labelWords z hz
    · intro z hz;rw [low z hz,get z hz];exact given.mapWords z hz
    · intro z hz;rw [uu z hz];exact given.featureWords z hz
    · intro z hz;rw [get z hz,vv z hz];exact given.productWords z hz
  · refine ⟨safe.label,?_,safe.feature,?_⟩
    · intro z hz;rw [low z hz];exact safe.inverse z hz
    · intro z hz e he;rw [get z hz];exact safe.product z hz e he
end NLARootBatch.MomentGeometry
end
