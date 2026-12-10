module

public import SpectralRegularisation.Implementation.RootBatchMomentMappedDotScanWork
public import SpectralRegularisation.Implementation.RootBatchMomentOrdinaryDotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def reserveMappedDot : List Assignment := [
  .literal 185390 0,.literal 185391 2,.add 185396 0 185390,
  .add 185357 31 185390,.mul 185392 185351 185391,
  .add 185358 185357 185392,.add 31 185358 185392,.literal 185359 0]
def routeMappedDot : List Assignment := [
  .literal 185390 0,.literal 185391 1,.literal 185392 2,
  .add 0 185351 185390,.literal 1 1,.add 15 185357 185390,.add 16 185358 185390,
  .add 17 31 185390,.add 185325 17 185391,.add 31 17 185392,.add 185393 17 185390]
def restoreMappedDot : List Assignment := [.add 0 185396 185390]
def gatheredMomentDot := sequenceProgram (program reserveMappedDot)
  (sequenceProgram mappedDotScan (sequenceProgram (program routeMappedDot)
    (sequenceProgram materializedMomentDot (program restoreMappedDot))))

/-- From physical feature words and an actual sparse inverse map, allocate
the supported operands, gather, multiply and publish one live moment. -/
theorem gathered_moment_dot (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (u v : ℕ→ℂ) (labels positions : ℕ→ℕ) (count : a.indices 185351=n)
    (labelSpan : ∀ i,i<n → a.indices 185350+i<a.indices 31)
    (mapSpan : ∀ i,i<n → a.indices 185355+labels i<a.indices 31)
    (featureSpan : ∀ i,i<n → mappedDotFeatureAt a i+2≤a.indices 31)
    (productSpan : ∀ i,i<n → a.indices 185356+2*positions i+2≤a.indices 31)
    (labelWords : ∀ i,i<n → a.memory (a.indices 185350+i)=(labels i:ℝ))
    (mapWords : ∀ i,i<n → a.memory (a.indices 185355+labels i)=(positions i:ℝ))
    (featureWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (mappedDotFeatureAt a i) 0=u i)
    (productWords : ∀ i,i<n → NLAPolynomialDegree.readComplex a.memory (a.indices 185356+2*positions i) 0=v i) :
    ∃ t f,execute gatheredMomentDot t a=some f ∧ Halted gatheredMomentDot f ∧
      t≤(∑ i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+45 ∧
      f.indices 185393=a.indices 31+4*n ∧ f.indices 31=a.indices 31+4*n+2 ∧
      f.indices 0=a.indices 0 ∧
      NLAPolynomialDegree.readComplex f.memory (f.indices 185393) 0=
        (8:ℂ)*(∑ i∈Finset.range n,star (u i)*v i) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨reserve,hr,_⟩ := program_correct reserveMappedDot a pc
  let b := {run reserveMappedDot a with pc:=0}
  have bi (k : ℕ) (out : k∉reserveMappedDot.map destination) : b.indices k=a.indices k := by
    change (run reserveMappedDot a).indices k=a.indices k
    apply run_index_outside
    intro instruction member equal
    exact out (List.mem_map.mpr ⟨instruction,member,equal.symm⟩)
  have bm : b.memory=a.memory := run_memory _ _
  have cfg : b.indices 185357=a.indices 31 ∧ b.indices 185358=a.indices 31+2*n ∧
      b.indices 31=a.indices 31+4*n ∧ b.indices 185359=0 ∧ b.indices 185396=a.indices 0 := by
    simp [b,reserveMappedDot,run,applyAssignment,destination,NLANaturalIndexCode.value,count] <;> omega
  rcases cfg with ⟨bl,br,bt,bz,save⟩
  have bn : b.indices 185351=n := (bi _ (by decide)).trans count
  have bf (i : ℕ) : mappedDotFeatureAt b i=mappedDotFeatureAt a i := by
    simp only [mappedDotFeatureAt,bi 185352 (by decide),bi 185353 (by decide),bi 185354 (by decide)]
  obtain ⟨uTime,c,gather,hg,gCost,gLeft,gRight,gOld,_,gTop⟩ := gather_mapped_dot b n u v labels positions bz bn
    (by rw [bl,br]) (by rw [br,bt];omega)
    (by intro i hi;rw [bi 185350 (by decide),bl];exact labelSpan i hi)
    (by intro i hi;rw [bi 185355 (by decide),bl];exact mapSpan i hi)
    (by intro i hi;rw [bf,bl];exact featureSpan i hi)
    (by intro i hi;rw [bi 185356 (by decide),bl];exact productSpan i hi)
    (by intro i hi;rw [bm,bi 185350 (by decide)];exact labelWords i hi)
    (by intro i hi;rw [bm,bi 185355 (by decide)];exact mapWords i hi)
    (by intro i hi;rw [bm,bf];exact featureWords i hi)
    (by intro i hi;rw [bm,bi 185356 (by decide)];exact productWords i hi)
  have gi (k : ℕ) (member : k∈[185351,185357,185358,185396]) : c.indices k=b.indices k := by
    apply execute_keeps_index _ _ _ _ _ _ gather
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
  let c0 := {c with pc:=0}
  obtain ⟨route,ht,_⟩ := program_correct routeMappedDot c0 rfl
  let d := {run routeMappedDot c0 with pc:=0}
  have dm : d.memory=c.memory := run_memory _ _
  have dc : d.indices 0=n ∧ d.indices 1=1 ∧ d.indices 15=b.indices 185357 ∧
      d.indices 16=b.indices 185358 ∧ d.indices 17=c.indices 31 ∧
      d.indices 185325=d.indices 17+1 ∧ d.indices 31=c.indices 31+2 ∧
      d.indices 185393=c.indices 31 ∧ d.indices 185390=0 ∧ d.indices 185396=a.indices 0 := by
    simp [d,c0,routeMappedDot,run,applyAssignment,destination,NLANaturalIndexCode.value,
      gi 185351 (by simp),gi 185357 (by simp),gi 185358 (by simp),gi 185396 (by simp),bn,save]
  rcases dc with ⟨dn,one,dl,dr,dp,adj,dt,pub,dz,ds⟩
  obtain ⟨e,dot,hd,value,old,ei⟩ := materialized_moment_dot d rfl n u v dn one adj
    (by intro i hi;rw [dm,dl];exact gLeft i hi)
    (by intro i hi;rw [dm,dr];exact gRight i hi)
  let e0 := {e with pc:=0}
  obtain ⟨restore,hs,_⟩ := program_correct restoreMappedDot e0 rfl
  let f := relocateState (program reserveMappedDot).length
    (relocateState mappedDotScan.length (relocateState (program routeMappedDot).length
      (relocateState materializedMomentDot.length (run restoreMappedDot e0))))
  have fm : f.memory=e.memory := run_memory _ _
  have fi (k : ℕ) (out : k≠0) : f.indices k=e.indices k := by
    simp [f,e0,relocateState,restoreMappedDot,run,applyAssignment,destination,NLANaturalIndexCode.value,out]
  have endPtr : c.indices 31=a.indices 31+4*n := gTop.trans bt
  have fp : f.indices 185393=a.indices 31+4*n :=
    (fi _ (by decide)).trans ((ei _ (by decide)).trans (pub.trans endPtr))
  have ft : f.indices 31=a.indices 31+4*n+2 := by
    rw [fi _ (by decide),ei _ (by decide),dt,endPtr]
  have original : f.indices 0=a.indices 0 := by
    have z := (ei 185390 (by decide)).trans dz
    have saved := (ei 185396 (by decide)).trans ds
    simp [f,e0,relocateState,restoreMappedDot,run,applyAssignment,destination,NLANaturalIndexCode.value,z,saved]
  refine ⟨8+1+(uTime+1+(11+1+(18*n+20+1+1))),f,
    execute_sequence _ _ _ _ _ _ _ reserve hr (execute_sequence _ _ _ _ _ _ _ gather hg
      (execute_sequence _ _ _ _ _ _ _ route ht (execute_sequence _ _ _ _ _ _ _ dot hd restore))),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hs))),
    by omega,fp,ft,original,?_,?_⟩
  · rw [fm,fp,←endPtr,←dp];exact value
  · intro x hx
    exact (congrFun fm x).trans ((old x (Or.inl (by rw [dp,endPtr];omega))).trans
      ((gOld x (by rw [bl];exact hx)).trans (congrFun bm x)))
#print axioms gathered_moment_dot
end NLARootBatch.MomentConstruction
end
