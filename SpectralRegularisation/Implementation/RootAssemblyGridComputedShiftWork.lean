module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapPreparedWork
public import SpectralRegularisation.Implementation.RootAssemblyGridGapSpectralWork
public import SpectralRegularisation.Implementation.RootAssemblyGridParentShiftWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyGridBuild
open scoped BigOperators

def computedShift := sequenceProgram prepareRadii registerShift

def oldValue (s : MachineState) (i : ℕ) := readComplex s.memory (s.indices 120004) i
def childValue (s : MachineState) (ell i : ℕ) := readComplex s.memory (s.indices 150100+2*(ell*ell)) i

/-- All grid radii, the integer square-root comparison, the doubled returned
child values, rectangle storage and both coordinate searches execute in
ordinary RAM. The caller supplies the compact retained array at index word
40 and its order-preserving correspondence to the old spectrum. -/
theorem computed_shift {p ell n : ℕ} (s : MachineState) (hn : p+ell=n) (hn2 : 2≤n) (he : 0<ell)
    (nword : s.indices 0=n) (eword : s.indices 114013=ell) (δ : ℝ)
    (δword : s.registers 90000=δ) (hδ : 0<δ)
    (vBefore : s.indices 40+2*p≤s.indices 31) (oBefore : s.indices 120004+2*n≤s.indices 31)
    (cBefore : s.indices 150100+2*(ell*ell)+2*ell≤s.indices 31)
    (labels : Fin p ↪ Fin n)
    (V : ∀ i : Fin p,valueAt s i=oldValue s (labels i))
    (inj : Function.Injective (fun j : Fin n=>oldValue s j))
    (bound : ∀ j : Fin n,‖oldValue s j‖≤2) :
    ∃ steps f,execute computedShift steps {s with pc:=0}=some f ∧ Halted computedShift f ∧
      steps ≤ 19650*(n+1)^3 ∧
      (∀ j,j<s.indices 31 ∨ s.indices 31+p+5*(p*ell)≤j → f.memory j=s.memory j) ∧
      (∀ j,101≤j → f.indices j=s.indices j ∧ f.registers j=s.registers j) ∧
      let z : ℂ:=⟨f.registers 8,f.registers 13⟩
      ‖z‖<δ/1024 ∧ ∀ (i : Fin p) (j : Fin ell),
        δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (fun a : Fin n=>oldValue s a) (labels i)/Real.sqrt ell)
          ≤ ‖oldValue s (labels i)-(2*childValue s ell j+z)‖ := by
  let gap (i : ℕ):=if h : i<p then NLASpectralBounds.nearestGap (fun a : Fin n=>oldValue s a) (labels ⟨i,h⟩) else 0
  have gp (i : Fin p) : gap i=NLASpectralBounds.nearestGap (fun a : Fin n=>oldValue s a) (labels i):=by simp [gap,i.isLt]
  have near (i : ℕ) (hi : i<p) : Nearest (valueAt s i) (fun j=>readComplex s.memory (s.indices 120004) j) n (gap i) := by
    have eq:=V ⟨i,hi⟩
    change valueAt s i=oldValue s (labels ⟨i,hi⟩) at eq
    rw [eq];simp only [gap,dif_pos hi]
    exact nearest_full hn2 (oldValue s) inj bound (labels ⟨i,hi⟩)
  obtain ⟨u,h,eh,hh,cu,r⟩:=prepared s p ell n hn he nword eword gap vBefore oBefore near
  choose tau hTau using (fun i : Fin p=>r.data i i.isLt)
  have gs (i : Fin p) : 0≤gap i:=by
    obtain ⟨j,_,_,e⟩:=(near i i.isLt).sample
    rw [←e];exact norm_nonneg _
  have gmass : (∑ i : Fin p,(gap i)^2)≤64 := by
    simp_rw [gp]
    exact nearest_mass (by omega) hn2 _ inj bound labels
  have read (base i : ℕ) (within : base+2*i+1<s.indices 31) : readComplex h.memory base i=readComplex s.memory base i := by
    simp only [readComplex,r.memory _ (Or.inl (show base+2*i<s.indices 31 by omega)),r.memory _ (Or.inl within)]
  have vv (i : Fin p) : oldValue s (labels i)=readComplex h.memory (h.indices 40) i := by
    rw [r.vbase,read _ _ (by have hi:=i.isLt;omega)]
    exact (V i).symm
  have cc (j : Fin ell) : childValue s ell j=readComplex h.memory (h.indices 150100+2*(ell*ell)) j := by
    rw [r.client,read _ _ (by have hj:=j.isLt;omega)];rfl
  obtain ⟨w,f,ef,hf,cw,mem,high,result⟩:=parent_shift h hn he r.dim r.child
    (by rw [r.vbase,r.frontier];omega) (by rw [r.client,r.frontier];omega)
    (by rw [r.rbase,r.frontier]) (fun i=>oldValue s (labels i)) (fun j=>childValue s ell j)
    (fun i : Fin p=>gap i) tau (h.registers 90) δ (r.delta.trans δword) hδ gs
    (fun i=>⟨(hTau i).1,(hTau i).2.1⟩) r.tlo r.thi gmass vv cc (by intro i;rw [r.rbase];exact (hTau i).2.2)
  have both:=execute_sequence prepareRadii registerShift {s with pc:=0} h f u w eh hh ef
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_⟩
  · have pn : p≤n:=by omega
    have en : ell≤n:=by omega
    have prod:=Nat.mul_le_mul_right (22*n+29) pn
    nlinarith only [cu,cw,prod,en,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  · intro j hj
    exact (mem j (by rw [r.frontier];omega)).trans (r.memory j (by omega))
  · intro j hj
    exact ⟨((high j (by omega)).1).trans ((r.high j hj).1),((high j (by omega)).2).trans ((r.high j hj).2)⟩
  · simpa only [relocateState,gp] using result

end NLARootAssemblyGridRadius
end
