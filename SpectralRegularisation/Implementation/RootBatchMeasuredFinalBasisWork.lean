module

public import SpectralRegularisation.Implementation.RootBatchMeasuredTriangularBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

/-- A coordinate error from each occupied triangular block accumulates before
the final basis multiplication. Coordinates beyond each height can be zero. -/
theorem triangular_sum_error {N k : ℕ} (n2 : 2≤N) (le : k≤N) (v w : Fin k→ℂ)
    (h : ∀ j,‖v j-w j‖≤1/(100000*(N:ℝ)^10)) :
    ‖(∑ j,v j)-(∑ j,w j)‖≤1/(100000*(N:ℝ)^9) := by
  have np : 0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j,‖v j-w j‖:=norm_sum_le _ _
    _ ≤ ∑ _ : Fin k,(1/(100000*(N:ℝ)^10)):=Finset.sum_le_sum (fun j _=>h j)
    _ = (k:ℝ)*(1/(100000*(N:ℝ)^10)):=by simp
    _ ≤ (N:ℝ)*(1/(100000*(N:ℝ)^10)):=by gcongr
    _ = _:=by field_simp <;> ring

theorem final_basis_error (a : MachineState) {N b rows w i : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (scene : ComplexGroup a N b rows w mat) (n2 : 2≤N) (hi : i<rows) (y : ℕ→ℂ) (v : ℂ)
    (observed : ‖v-trueComplexProduct a w mat i‖≤4*rowTolerance N b)
    (words : ∀ j<w,‖splitInput a j-y j‖≤1/(100000*(N:ℝ)^9)) :
    ‖v-referenceDot mat y w i‖≤1/(10000*(N:ℝ)^8) := by
  have nr : (2:ℝ)≤N:=by exact_mod_cast n2
  have np : 0<(N:ℝ):=by linarith
  have epos : 0≤1/(100000*(N:ℝ)^9):=by positivity
  have h:=reference_dot_error mat (splitInput a) y w i _ epos (fun p j hj=>scene.entries p i hi j hj) words
  change ‖trueComplexProduct a w mat i-referenceDot mat y w i‖≤_ at h
  have m:=scaled_mesh_error N b n2 scene.parameters.budget
  have p : (N:ℝ)^8≤(N:ℝ)^12:=pow_le_pow_right₀ (by linarith) (by decide)
  have d : 1/(1000000*(N:ℝ)^12)≤1/(100000*(N:ℝ)^8):=by
    apply one_div_le_one_div_of_le (by positivity);nlinarith only [p,pow_nonneg np.le 12]
  have tol : 0≤rowTolerance N b:=by unfold rowTolerance groupMesh groupScale;positivity
  have term:=mul_le_mul_of_nonneg_right (show (w:ℝ)≤N by exact_mod_cast scene.parameters.small) (show 0≤2*(1/(100000*(N:ℝ)^9)) by positivity)
  have same : (N:ℝ)*(2*(1/(100000*(N:ℝ)^9)))=2*(1/(100000*(N:ℝ)^8)):=by field_simp <;> ring
  rw [same] at term
  have tri:=dist_triangle v (trueComplexProduct a w mat i) (referenceDot mat y w i)
  simp only [dist_eq_norm] at tri
  have limit : 3*(1/(100000*(N:ℝ)^8))≤1/(10000*(N:ℝ)^8):=by
    field_simp <;> norm_num <;> positivity
  linarith only [tri,h,term,observed,m,d,tol,limit]

theorem final_basis_product {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat)
    (start : a.indices 132752=0) (one : a.indices 132758=1) (gain : a.registers 132799=1) (n2 : 2≤N)
    (y : ℕ→ℂ) (words : ∀ j<w,‖splitInput a j-y j‖≤1/(100000*(N:ℝ)^9)) :
    ∃ t f,execute packedBlockProgram t a=some f ∧ Halted packedBlockProgram f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+30*rows+2 ∧
      f.indices 31=a.indices 31+4*(w+rows) ∧
      (∀ i<rows,‖complexWord f.memory (f.indices 31+2*i)-referenceDot mat y w i‖≤1/(10000*(N:ℝ)^8)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,f,ex,hh,cost,top,vals,old⟩:=packed_block a pc scene start one
  refine ⟨t,f,ex,hh,cost,top,?_,old⟩;intro i hi
  obtain ⟨v,vw,err⟩:=vals i hi
  rw [vw,gain];simp only [Complex.ofReal_one,one_mul]
  exact final_basis_error a scene n2 hi y v err words
end NLARootBatch.Packed
end
