module

public import SpectralRegularisation.Implementation.RootBatchAcceptedRecordErrorWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalPhaseWork

@[expose] public section

/-! The discriminant/phase caller preserves earlier pending records
and both coordinate and nominal input arrays below its working arena. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation

structure InputSpan (n top : ℕ) (s : MachineState) : Prop where
  a : s.indices 130803+2*n≤top
  b : s.indices 130804+2*n≤top
  u : s.indices 130805+n≤top
  v : s.indices 130806+n≤top

theorem read_before {n top ptr : ℕ} (a b : ℕ→ℝ) (same : ∀ i,i<top → a i=b i)
    (bound : ptr+2*n≤top) (i : Fin n) :
    NLAPolynomialDegree.readComplex a ptr i.val=NLAPolynomialDegree.readComplex b ptr i.val := by
  unfold NLAPolynomialDegree.readComplex
  have:=i.isLt
  congr 1 <;> apply same <;> omega

theorem input_vectors_frame {n top : ℕ} {a f : MachineState} (span : InputSpan n top a)
    (mem : ∀ i,i<top → f.memory i=a.memory i) (ix : ∀ i,40520 ≤ i → f.indices i=a.indices i) :
    (inputTerm n f).a=(inputTerm n a).a ∧ (inputTerm n f).b=(inputTerm n a).b ∧
      (inputTerm n f).u0=(inputTerm n a).u0 ∧ (inputTerm n f).v0=(inputTerm n a).v0 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i;unfold inputTerm;rw [ix 130803 (by decide)];exact read_before _ _ mem span.a i
  · funext i;unfold inputTerm;rw [ix 130804 (by decide)];exact read_before _ _ mem span.b i
  · funext i;unfold inputTerm;rw [ix 130805 (by decide)];apply mem;have:=i.isLt;have:=span.u;omega
  · funext i;unfold inputTerm;rw [ix 130806 (by decide)];apply mem;have:=i.isLt;have:=span.v;omega

theorem old_record_frame {n base k j top : ℕ} (a b : ℕ→ℝ) (same : ∀ i,i<top → a i=b i)
    (live : recordBase n base k≤top) (lt : j<k) :
    storedTerm n (recordBase n base j) a=storedTerm n (recordBase n base j) b := by
  let T:=recordBase n base j
  have span : T+(6*n+2)≤top:=by
    have le:=Nat.mul_le_mul_left (6*n+2) (show j+1≤k by omega)
    rw [Nat.mul_add,Nat.mul_one] at le
    unfold recordBase at live;dsimp [T,recordBase];omega
  change storedTerm n T a=storedTerm n T b
  unfold storedTerm
  congr 1
  · exact Complex.ext (same _ (by omega)) (same _ (by omega))
  · funext i;exact read_before _ _ same (by omega) i
  · funext i;exact read_before _ _ same (by omega) i
  · funext i;exact same _ (by have:=i.isLt;omega)
  · funext i;exact same _ (by have:=i.isLt;omega)

theorem prior_matrices_frame {n base k top : ℕ} (B E X W : CMatrix n) (a b : ℕ→ℝ)
    (same : ∀ i,i<top → a i=b i) (live : recordBase n base k≤top) :
    currentMatrix B X W base k a=currentMatrix B X W base k b ∧ proxyMatrix E base k a=proxyMatrix E base k b := by
  constructor
  · unfold currentMatrix;congr 1
    exact Finset.sum_congr rfl (fun j hj=>congrArg (actual X W) (old_record_frame a b same live (Finset.mem_range.mp hj)))
  · unfold proxyMatrix;congr 1
    exact Finset.sum_congr rfl (fun j hj=>congrArg nominal (old_record_frame a b same live (Finset.mem_range.mp hj)))

end NLARootBatch.Log
end
