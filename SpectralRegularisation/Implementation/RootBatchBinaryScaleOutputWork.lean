module

public import SpectralRegularisation.Implementation.RootBatchMatchedPhysicalScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLADyadicCoarseBracketMachine NLADyadicRootBracket

def isBinaryScale (P : ℝ) : Prop := ∃ k : ℤ,P=(2:ℝ)^k

theorem binary_coarse_endpoint (j : ℕ) : isBinaryScale (64*(1/2:ℝ)^j) := by
  refine ⟨6-(j:ℤ),?_⟩;rw [zpow_sub₀ (by norm_num : (2:ℝ)≠0),zpow_natCast]
  norm_num [one_div,inv_pow,div_eq_mul_inv]
  simpa only [one_div,inv_pow]

theorem binary_restore (r u : ℝ) (hu : isBinaryScale u) : isBinaryScale (restoredScale r u) := by
  obtain ⟨k,hk⟩:=hu
  have half : isBinaryScale (u/2):=by
    refine ⟨k-1,?_⟩;rw [hk,zpow_sub₀ (by norm_num : (2:ℝ)≠0),zpow_one]
  have near : isBinaryScale (nearestUpper ((lowerLength r)^2) u):=by
    unfold nearestUpper;split_ifs <;> first | exact half | exact ⟨k,hk⟩
  unfold restoredScale
  split_ifs
  · obtain ⟨p,hp⟩:=near;exact ⟨-p,by rw [hp,zpow_neg]⟩
  · exact near
theorem raw_dyadic_scale (a : MachineState) (pc : a.pc=0) (r : ℝ) (rp : 0<r) (word : a.registers 132600=r^2)
    (B : ℕ) (exponent : a.indices 140=B) (small : (1/2:ℝ)^B<lowerLength r) :
    ∃ t f,execute rawScaleCode t a=some f ∧ Halted rawScaleCode f ∧
      t≤56*(Nat.clog 2 (B+6)+1)+36 ∧ isBinaryScale (f.registers 132605) ∧ 0<f.registers 132605 ∧ r^2≤2*(f.registers 132605)^2 ∧
      (f.registers 132605)^2≤2*r^2 ∧ (∀ x,x<a.indices 125 → f.memory x=a.memory x) := by
  have lp : 0<lowerLength r:=by unfold lowerLength;split_ifs <;> positivity
  have high : lowerLength r≤64:=by
    unfold lowerLength
    split_ifs with gt
    · have ih:=inv_le_one_of_one_le₀ gt.le;linarith
    · linarith
  obtain ⟨head,hhead⟩:=prepare_scale a pc r rp word
  let c:={scalePrepared a r with pc:=0}
  obtain ⟨t,f,run,h,_,value,mem,_,reg,clock⟩:=coarseProgram_correct 2 (by decide) (lowerLength r) lp.le B
    (a.indices 125) c rfl exponent rfl (by simp [c,scalePrepared]) (by simp [c,scalePrepared])
  obtain ⟨j,dy,lower,upper,_⟩:=coarseBin_certificate (lowerLength r) B small high
  let u:=coarseBinUpper (lowerLength r) B
  have qw : f.registers 132600=r^2:=by
    rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];simpa [c,scalePrepared] using word
  have qs : f.registers 10=(lowerLength r)^2:=by
    rw [reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)];simp [c,scalePrepared]
  obtain ⟨tail,done⟩:=choose_scale {f with pc:=0} rfl r u rp (lp.trans_le upper) qw qs value
  have both:=execute_sequence _ _ _ _ _ _ _ run h tail
  have stop:=halted_sequence coarseProgram chooseScale _ done
  have all:=execute_sequence _ _ _ _ _ _ _ head hhead both
  obtain ⟨p,lo,hi⟩:=restored_window r u rp lower upper
  have binary : isBinaryScale u:=by unfold u;rw [dy];exact binary_coarse_endpoint j
  refine ⟨_,_,all,halted_sequence _ _ _ stop,?_,binary_restore r u binary,p,lo,hi,?_⟩
  · change 4+1+(t+1+8)≤_
    have c2 : Nat.clog 2 (2+1)=2:=by decide
    rw [c2] at clock;omega
  · intro x hx;exact mem x (Or.inl hx)

theorem physical_candidate_dyadic (a : MachineState) (pc : a.pc=0) (B : ℕ) (exp : a.indices 140=B)
    (N V : ℝ) (np : 0<N) (vp : 0≤V) (near : 399*N/400≤V ∧ V≤401*N/400)
    (bounds : 19*V^2/20≤a.memory (a.indices 132699) ∧ a.memory (a.indices 132699)≤21*V^2/20)
    (span : (1/2:ℝ)^B<lowerLength (Real.sqrt (a.memory (a.indices 132699)))) :
    ∃ t f,execute selectedScaleCode t a=some f ∧ Halted selectedScaleCode f ∧
      t≤56*(Nat.clog 2 (B+6)+1)+38 ∧ isBinaryScale (f.registers 132605) ∧ N/2≤f.registers 132605 ∧ f.registers 132605≤2*N ∧
      (∀ x,x<a.indices 125 → f.memory x=a.memory x) := by
  let w:=a.memory (a.indices 132699)
  have wpos : 0<w:=by
    have vpos : 0<V:=by linarith only [np,near.1]
    exact (by positivity : 0<19*V^2/20).trans_le bounds.1
  let r:=Real.sqrt w
  let c:={loadedScale a with pc:=0}
  have read : execute scaleInput 1 a=some (loadedScale a):=by simp [execute,step,pc,scaleInput,loadedScale]
  have sq : r^2=w:=Real.sq_sqrt wpos.le
  obtain ⟨t,f,ex,h,clk,dy,p,lo,hi,keep⟩:=raw_dyadic_scale c rfl r (Real.sqrt_pos.mpr wpos)
    (by simp [c,loadedScale,sq,w]) B exp span
  rw [sq] at lo hi
  obtain ⟨sl,su⟩:=true_scale_window N _ V np.le p vp near w bounds lo hi
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ read (show Halted scaleInput (loadedScale a) from rfl) ex,
    halted_sequence _ _ _ h,by omega,dy,sl,su,keep⟩
end NLARootBatch.Packed
end
