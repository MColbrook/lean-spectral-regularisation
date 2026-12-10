module

public import SpectralRegularisation.Implementation.RootBatchGroupReadBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

theorem GroupWordFrame.basis {a f : MachineState} {N b B : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (h : GroupWordFrame a f B) (cols : ∀ z,a.indices (columnPort z)+N≤B) (bias : ∀ z,a.indices (biasPort z)+N≤B) (p : PendingThin a N b N N mat) :
    PendingThin f N b N N mat :=by
  have cp (z : Bool) : f.indices (columnPort z)=a.indices (columnPort z):=by
    cases z <;> first | exact h.directory (3,132707) (by decide +kernel) | exact h.directory (4,132708) (by decide +kernel)
  have bp (z : Bool) : f.indices (biasPort z)=a.indices (biasPort z):=by
    cases z <;> first | exact h.directory (5,132709) (by decide +kernel) | exact h.directory (6,132710) (by decide +kernel)
  refine ⟨⟨(h.directory (0,132700) (by decide +kernel)).trans p.parameters.count,(h.directory (1,132701) (by decide +kernel)).trans p.parameters.height,
    (h.directory (2,132702) (by decide +kernel)).trans p.parameters.bits,(h.reals (15,132730) (by decide +kernel)).trans p.parameters.mesh,
    (h.reals (16,132731) (by decide +kernel)).trans p.parameters.limit,(h.reals (17,132732) (by decide +kernel)).trans p.parameters.radix,
    (h.reals (18,132733) (by decide +kernel)).trans p.parameters.place,p.parameters.positive,p.parameters.small,p.parameters.budget⟩,p.entries,?_,?_,?_⟩
  · intro z;rw [cp,h.front];exact p.cs z
  · intro z;rw [bp,h.front];exact p.bs z
  · intro z;rw [cp,bp];exact (p.resident z).transport _ (cols z) (bias z) h.words

/-- A per-coordinate sum of count errors bounded by the group error gives
the input tolerance of the last packed basis multiplication. -/
theorem target_accum_error {N count : ℕ} (N2 : 2≤N) (size : count≤N) :
    (count:ℝ)*(1/(100000*(N:ℝ)^10))≤1/(100000*(N:ℝ)^9) :=by
  have np : (0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
  calc
    _ ≤ (N:ℝ)*(1/(100000*(N:ℝ)^10)):=by gcongr
    _ = _:=by field_simp

theorem sum_entry_amplitude {N b : ℕ} (N2 : 2≤N) {x y : ℂ}
    (ideal : ‖y‖≤3) (err : ‖x-y‖≤1/(100000*(N:ℝ)^9)) : ‖x‖≤16*(N:ℝ)*groupScale b :=by
  have nr : (2:ℝ)≤N:=by exact_mod_cast N2
  have nlarge : (1:ℝ)≤(N:ℝ)^9:=one_le_pow₀ (by linarith)
  have el : 1/(100000*(N:ℝ)^9)≤1:=by rw [div_le_one (by positivity)];linarith
  have scale : (1:ℝ)≤groupScale b:=by
    have hn : 0<(2:ℕ)^b:=by positivity
    unfold groupScale;exact_mod_cast (show 1≤(2:ℕ)^b by omega)
  have prod:=mul_le_mul nr scale (by norm_num : (0:ℝ)≤1) (by linarith : (0:ℝ)≤N)
  have triangle:=norm_add_le (x-y) y;rw [sub_add_cancel] at triangle
  nlinarith only [ideal,err,el,prod,triangle]
end NLARootBatch.Packed
end
