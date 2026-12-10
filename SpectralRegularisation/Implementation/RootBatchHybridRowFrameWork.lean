module

public import SpectralRegularisation.Implementation.RootBatchHybridRowWork
public import SpectralRegularisation.Implementation.RootBatchRoutedRowWriteFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient NLARealRegisterFrames

theorem hybrid_registers {s f : MachineState} {t : ℕ} (run : execute hybridRow t s=some f) :
    f.indices 31=s.indices 31 ∧ (∀ q : ℕ, 132700 ≤ q → f.indices q=s.indices q) ∧ (∀ q : ℕ, 132700 ≤ q → f.registers q=s.registers q) := by
  refine ⟨execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run,?_,?_⟩
  · apply execute_keeps_large_indices _ _ _ _ _ _ run
    unfold programIndexWritesBelow;decide +kernel
  · apply execute_keeps_large_reals _ _ _ _ _ _ run
    unfold programRealWritesBelow;decide +kernel

theorem hybrid_row_full_frame (a : MachineState) (pc : a.pc=0) (z pole : ℂ) (T N : ℝ) (tp : 0<T)
    (scale : a.registers 132734=T) (n2 : 2≤N) (budget : (2*N)^4≤T)
    (zw : complexWord a.memory (a.indices 132750)=z) (pw : complexWord a.memory (poleRowAddr a)=pole)
    (zs : a.indices 132750+2≤a.indices 31) (ps : poleRowAddr a+2≤a.indices 31) (apart : z≠pole)
    (A B C D : ℝ) (data : ∀ k : Fin 4,|a.memory (farProductAddr a k.val)-(![A,B,C,D] : Fin 4→ℝ) k|≤
      N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)) :
    ∃ t f,execute hybridRow t a=some f ∧ Halted hybridRow f ∧
      t≤82+(if ‖z-pole‖<1/(4*T) then 18*a.indices 132755 else 0) ∧
      (‖z-pole‖<1/(4*T) → complexWord f.memory (farOutputAddr a)=nearRowSum a/(z-pole)) ∧
      (1/(4*T)≤‖z-pole‖ → ‖complexWord f.memory (farOutputAddr a)-
        ((((A-B:ℝ):ℂ)+((C+D:ℝ):ℂ)*Complex.I)/(z-pole))‖≤1/(1000000*N^12)) ∧
      (∀ x,x≠a.indices 31 → x≠a.indices 31+1 → x≠farOutputAddr a → x≠farOutputAddr a+1 → f.memory x=a.memory x) := by
  obtain ⟨first,stop⟩:=pole_test_exec a pc
  let c:={tested a with pc:=0}
  obtain ⟨mem,front,ix,_⟩:=tested_frames a
  have cm : c.memory=a.memory:=mem
  have cf : c.indices 31=a.indices 31:=front
  have high (q : ℕ) (b : 132700≤q) : c.indices q=a.indices q:=ix q b
  have node : c.indices 132750=a.indices 132750:=high _ (by decide)
  have poleAddr : poleRowAddr c=poleRowAddr a:=by simp only [poleRowAddr,high 132751 (by decide),high 132752 (by decide)]
  have out : farOutputAddr c=farOutputAddr a:=by simp only [farOutputAddr,cf,high 132752 (by decide)]
  have ca : complexWord c.memory (c.indices 132750)=z:=by rw [cm,node];exact zw
  have cb : complexWord c.memory (poleRowAddr c)=pole:=by rw [cm,poleAddr];exact pw
  have cx : c.indices 132750+2≤c.indices 31:=by rw [node,cf];exact zs
  have cy : poleRowAddr c+2≤c.indices 31:=by rw [poleAddr,cf];exact ps
  have test : c.registers 12<c.registers 13 ↔ ‖z-pole‖<1/(4*T):=test_matches_distance a z pole T tp zw pw scale
  by_cases tiny : ‖z-pole‖<1/(4*T)
  · obtain ⟨f,ex,h,res,keep⟩:=near_row_writes c rfl z pole ca cb cx cy apart
    have branch:=pole_branch_tiny routedNearRow routedFarRow c f _ rfl (test.mpr tiny) ex h
    have eq : nearRowSum c=nearRowSum a:=by
      simp only [nearRowSum,exactRowAddr,cm,high 132754 (by decide),high 132752 (by decide),
        high 132755 (by decide),high 132756 (by decide),high 132757 (by decide)]
    rw [out,eq] at res
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first stop branch.1,halted_sequence _ _ _ branch.2,?_,
      fun _=>res,fun far=>False.elim (tiny.not_ge far),fun x x1 x2 y1 y2=>(keep x (cf.symm ▸ x1) (cf.symm ▸ x2) (out.symm ▸ y1) (out.symm ▸ y2)).trans (congrFun cm x)⟩
    rw [if_pos tiny,high 132755 (by decide)];omega
  · have far : 1/(4*T)≤‖z-pole‖:=le_of_not_gt tiny
    have pos:=(by positivity : 0<1/(4*T)).trans_le far
    have recip : ‖z-pole‖⁻¹≤4*T:=by
      rw [one_div] at far
      simpa only [inv_inv] using (inv_le_inv₀ pos (inv_pos.mpr (by positivity))).2 far
    have addrs (k : ℕ) : farProductAddr c k=farProductAddr a k:=by
      simp only [farProductAddr,farRowBase,cf,high 132700 (by decide),high 132701 (by decide),high 132752 (by decide)]
    obtain ⟨f,ex,h,res,_⟩:=far_row_compute12 c rfl z pole ca cb cx cy apart N T n2 budget recip A B C D
      (fun k=>by rw [cm,addrs];exact data k)
    obtain ⟨g,exG,_,_,keep⟩:=far_row_writes c rfl z pole ca cb cx cy apart N T n2 budget recip A B C D
      (fun k=>by rw [cm,addrs];exact data k)
    have eq : f=g:=Option.some.inj (ex.symm.trans exG);subst g
    have branch:=pole_branch_far routedNearRow routedFarRow c f _ rfl (le_of_not_gt (fun h=>tiny (test.mp h))) ex h
    rw [out] at res
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first stop branch.1,halted_sequence _ _ _ branch.2,?_,
      fun h=>False.elim (tiny h),fun _=>res,fun x x1 x2 y1 y2=>(keep x (cf.symm ▸ x1) (cf.symm ▸ x2) (out.symm ▸ y1) (out.symm ▸ y2)).trans (congrFun cm x)⟩
    rw [if_neg tiny];decide
end NLARootBatch.Packed
end
