module

public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedGramDepthsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBothMeasuredGramArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramTreeRegistersWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedGramCachesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredMomentSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootBatch.MomentGeometry
theorem observed_gram_caches_and_depths_with_arena {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {b ready selected:MachineState}
    (obs:RoundObservation p A base k b ready selected) (flag:selected.indices 114016=2) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=p.n) (n2:2≤p.n) (R:Bool→ℕ→ℕ→ℂ)
    (live:∀ side,a.indices (gramRBank side)+2*(p.n*p.n)≤a.indices 31)
    (input:∀ side,∀ i<p.n,∀ j<p.n,NLAPolynomialDegree.readComplex a.memory (a.indices (gramRBank side)) (j*p.n+i)=R side i j)
    (norm:∀ side,∀ i<p.n,∀ j<p.n,‖R side i j‖≤4):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let τ:=spatialCutoff p.n
    let d:=highCount level τ
    let precision:=momentPrecision τ p.n
    a.indices 180012=groupCount level → (∀ g,StoredRun level (a.indices 180013) g a.memory) →
    ∃ t f,execute observedGramProgram t a=some f ∧ Halted observedGramProgram f ∧
      t≤observedGramClock p.n (groupCount level) d τ ∧ f.indices 31≤a.indices 31+52*(p.n+1)^2 ∧
      (∀ side,a.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram p.n d precision (R side) (f.indices (gramResultPort side)) f) ∧
      f.indices 180000=p.n ∧ f.indices 185150=d ∧ f.indices 186203=precision ∧ f.indices 185151=τ ∧ f.indices 190302=τ+14 ∧ f.indices 190379=taylorDepth τ p.n ∧
      (∀ i:Fin p.n,i.val<d ↔ τ<2^(level i)) ∧ d*τ≤322*p.n*p.L ∧ d≤p.n ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=a.indices i ∧ f.registers i=a.registers i):=by
  intro levels level τ d prec count rows
  obtain ⟨u,s,first,hs,time,cut,threshold,accuracy,degree,tree,mem,ordering,mass,leN,_,N,_,ix,re⟩:=
    setup_observed_moments obs flag a pc dim count rows
  change s.indices 185150=d at cut
  change s.indices 186203=prec at accuracy
  rw [cut] at mass leN ordering
  let c:MachineState:={s with pc:=0}
  have top:c.indices 31=a.indices 31:=ix _ (by decide) (by decide) (by decide) (by decide)
  have ptr(side:Bool):c.indices (gramRBank side)=a.indices (gramRBank side):=by
    cases side <;>exact ix _ (by decide) (by decide) (by decide) (by decide)
  have bound(side:Bool):c.indices (gramRBank side)+2*(p.n*p.n)≤c.indices 31:=by rw [ptr,top];exact live side
  have reads(side:Bool)(i:ℕ)(hi:i<p.n)(j:ℕ)(hj:j<p.n):NLAPolynomialDegree.readComplex c.memory (c.indices (gramRBank side)) (j*p.n+i)=R side i j:=by
    rw [ptr];change NLAPolynomialDegree.readComplex s.memory _ _=_;rw [mem];exact input side i hi j hj
  obtain ⟨v,g,second,hg,bill,area,banks,order,head,pr,old,back⟩:=both_measured_grams_with_arena c rfl p.n d prec R n2 leN N cut accuracy bound reads norm
  have extra:=both_grams_keep_tree_depths second
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hs second,halted_sequence _ _ _ hg,?_,?_,?_,order,head,pr,extra.1.trans threshold,(extra.2 _ (by decide)).trans tree,(extra.2 _ (by decide)).trans degree,ordering,mass,leN,?_,?_⟩
  · change u+1+v≤observedGramClock p.n (groupCount level) d τ
    change u≤13*groupCount level+8*Nat.clog 2 (2*p.n)+11*Nat.clog 2 (d+1)+62 at time
    unfold observedGramClock;change v≤2*(3*Nat.clog 2 (2*p.n)+18+4200*p.n*p.n*(momentPackingBits p.n (momentPrecision τ p.n)+1))+1 at bill;omega
  · change g.indices 31≤_;rwa [top] at area
  · intro side;exact ⟨top ▸ (banks side).1,⟨(banks side).2.span,(banks side).2.entries⟩⟩
  · intro x hx;exact (old x (top ▸ hx)).trans (congrFun mem x)
  · intro i lo hi
    have cx:c.indices i=a.indices i:=ix _ (by omega) (by unfold highIndexChanges;simp;omega) (by simp;omega) (by omega)
    have cr:c.registers i=a.registers i:=re _ (by omega) (by omega)
    exact ⟨(back _ lo hi).1.trans cx,(back _ lo hi).2.trans cr⟩
end NLARootBatch.MomentConstruction
end
