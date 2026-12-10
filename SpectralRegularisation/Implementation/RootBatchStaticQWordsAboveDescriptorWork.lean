module

public import SpectralRegularisation.Implementation.RootAssemblyQGroupWriteTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLARootBatch.TriangularPreparation
/-- Both descriptor traversals may overwrite their occupied records. Each final
tail and all of its packed column and bias words lie in the protected complement. -/
theorem lower_and_group_writes_preserve_q {n b N : ℕ} {a f : MachineState} {q:ℕ→ℕ} {raw:Bool→ℕ→ℕ→ℝ}
    (side:Bool) (cap:ℕ) (capLive:cap≤a.indices 31) (count:a.indices 180012=N)
    (split:a.indices 183041=a.indices 183040+21*(N+1))
    (r:FinalQRecord n b (tailAddress side a) cap a.memory q raw)
    (room:tailAddress side a+21≤cap)
    (fresh:∀ p:Bool,a.indices 183040+42*(N+1)≤q (if p then 4 else 3) ∧ a.indices 183040+42*(N+1)≤q (if p then 6 else 5))
    (old:∀ y,a.indices 183040≤y → y<a.indices 31 → (∀ s:Bool,y<a.indices (descriptorArenaPort s) ∨
      a.indices (descriptorArenaPort s)+21*N≤y) → f.memory y=a.memory y):
    FinalQRecord n b (tailAddress side a) cap f.memory q raw:=by
  have mask (y:ℕ) (high:a.indices 183040+42*(N+1)≤y):
      ∀ s:Bool,y<a.indices (descriptorArenaPort s) ∨ a.indices (descriptorArenaPort s)+21*N≤y:=by
    intro s;right;cases s
    · change a.indices 183040+21*N≤y;omega
    · change a.indices 183041+21*N≤y;omega
  apply r.transport le_rfl
  · intro off ho
    apply old _ (by unfold tailAddress;cases side <;> simp [descriptorArenaPort] <;> omega) (by omega)
    unfold tailAddress;rw [count]
    intro other;cases side <;> cases other <;> simp only [descriptorArenaPort,Bool.false_eq_true,if_false,if_true] <;> omega
  · intro p j hj
    have lo:=(fresh p).1;have hi:=r.columns p
    exact old _ (by omega) (by omega) (mask _ (by omega))
  · intro p i hi
    have lo:=(fresh p).2;have top:=r.biases p
    exact old _ (by omega) (by omega) (mask _ (by omega))
end NLARootBatch.FinalQ
end
