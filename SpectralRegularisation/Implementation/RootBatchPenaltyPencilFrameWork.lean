module

public import SpectralRegularisation.Implementation.RootBatchPenaltyCachedEndpointWork
public import SpectralRegularisation.Implementation.RootBatchPencilPhaseUpdateWork

@[expose] public section

/-! All live pencil input panels, previously accepted records and
four direction arrays survive the completed proxy-coefficient query. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation NLARootBatch.Proxy NLAFFTClientReferenceCauchyPencilCharpolyValues

theorem words_rect {r c : ℕ} (i : Fin r) (j : Fin c) : i.val*c+j.val<r*c:=by
  calc
    _ < i.val*c+c:=Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*c:=by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ _:=Nat.mul_le_mul_right c i.isLt

theorem ledger_frame {n k base top : ℕ} (seed : Term n) {a b : ℕ→ℝ}
    (mem : ∀ i,i<top → b i=a i) (past : recordBase n base k≤top) :
    ledgerTerms seed base k b=ledgerTerms seed base k a := by
  funext j
  refine Fin.cases rfl (fun i=>?_) j
  exact old_record_frame b a mem past i.isLt

theorem pencil_arrays_frame {n h lambda K L R x y top : ℕ} (a b : MachineState)
    (ports : PencilPorts n h lambda K L R x y top a) (mem : ∀ i,i<top → b.memory i=a.memory i) :
    lambdaVector n lambda b.memory=lambdaVector n lambda a.memory ∧
    smallMatrix h K b.memory=smallMatrix h K a.memory ∧
    leftMatrix n h L b.memory=leftMatrix n h L a.memory ∧
    rightMatrix n h R b.memory=rightMatrix n h R a.memory ∧
    lambdaVector n x b.memory=lambdaVector n x a.memory ∧ lambdaVector n y b.memory=lambdaVector n y a.memory := by
  refine ⟨funext (read_before _ _ mem ports.muLive),?_,?_,?_,funext (read_before _ _ mem ports.xLive),
    funext (read_before _ _ mem ports.yLive)⟩
  · ext i j;exact read_before _ _ mem (by simpa only [Nat.mul_assoc] using ports.weightLive) ⟨_,words_rect i j⟩
  · ext i j;exact read_before _ _ mem (by simpa only [Nat.mul_assoc] using ports.leftLive) ⟨_,words_rect i j⟩
  · ext i j;exact read_before _ _ mem (by simpa only [Nat.mul_assoc] using ports.rightLive) ⟨_,words_rect i j⟩

theorem cached_direction_frame {n top : ℕ} (a b : MachineState) (span : InputSpan n top a)
    (mem : ∀ i,i<top → b.memory i=a.memory i)
    (ix : ∀ i,clean i → (i<131100 ∨ 131119 < i) → b.indices i=a.indices i) :
    (inputTerm n b).a=(inputTerm n a).a ∧ (inputTerm n b).b=(inputTerm n a).b ∧
      (inputTerm n b).u0=(inputTerm n a).u0 ∧ (inputTerm n b).v0=(inputTerm n a).v0 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i;unfold inputTerm;rw [ix 130803 (by decide) (by decide)];exact read_before _ _ mem span.a i
  · funext i;unfold inputTerm;rw [ix 130804 (by decide) (by decide)];exact read_before _ _ mem span.b i
  · funext i;unfold inputTerm;rw [ix 130805 (by decide) (by decide)];apply mem;have:=i.isLt;have:=span.u;omega
  · funext i;unfold inputTerm;rw [ix 130806 (by decide) (by decide)];apply mem;have:=i.isLt;have:=span.v;omega

end NLARootBatch.Log
end
