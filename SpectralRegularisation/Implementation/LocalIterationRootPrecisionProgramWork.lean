module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.LocalIterationRootMatchingPrecisionWork
public import SpectralRegularisation.Implementation.LocalIterationStoredReferenceWork

@[expose] public section

/-! Exactly thirteen ordinary Nat instructions compute the root precision
from actual dimension0 and retained level91010. The true spectrum, H, an
accuracy certificate and an execution trace are absent from the inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationRootPrecisionProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLALocalIterationStoredReference

def exponent (n L : ℕ) : ℕ := (256*n*(L+1))^8
def requestedBits (n L : ℕ) : ℕ := 64*n*n*(exponent n L+1)

def assignments : List Assignment := [
  .literal 98000 256,.literal 98001 64,.literal 98002 1,
  .add 98003 91010 98002,.mul 98004 98000 0,.mul 98005 98004 98003,
  .mul 98006 98005 98005,.mul 98007 98006 98006,.mul 98008 98007 98007,
  .add 98009 98008 98002,.mul 98010 0 0,.mul 98011 98001 98010,
  .mul 4500 98011 98009]

def precisionProgram : Program := program assignments

theorem length : assignments.length=13 := rfl
theorem safe : Safe assignments := by decide

theorem index_frame (s : MachineState) (i : ℕ) (h4500 : i ≠ 4500)
    (hout : i < 98000 ∨ 98012 ≤ i) : (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [assignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> omega

theorem values (s : MachineState) :
    (run assignments s).indices 98008=exponent (order s) (s.indices 91010) ∧
    (run assignments s).indices 4500=requestedBits (order s) (s.indices 91010) := by
  let t:=run assignments s
  have equations:=run_equations assignments safe s
  have literal (d v : ℕ) (hm : Assignment.literal d v ∈ assignments) : t.indices d=v := by
    exact equations (.literal d v) hm
  have mul (d l r : ℕ) (hm : Assignment.mul d l r ∈ assignments) :
      t.indices d=t.indices l*t.indices r := by
    exact equations (.mul d l r) hm
  have add (d l r : ℕ) (hm : Assignment.add d l r ∈ assignments) :
      t.indices d=t.indices l+t.indices r := by
    exact equations (.add d l r) hm
  have h256:=literal 98000 256 (by simp [assignments])
  have h64:=literal 98001 64 (by simp [assignments])
  have h1:=literal 98002 1 (by simp [assignments])
  have hN : t.indices 0=order s:=index_frame s 0 (by decide) (by decide)
  have hL : t.indices 91010=s.indices 91010:=index_frame s 91010 (by decide) (by decide)
  have h3:=add 98003 91010 98002 (by simp [assignments])
  have h4:=mul 98004 98000 0 (by simp [assignments])
  have h5:=mul 98005 98004 98003 (by simp [assignments])
  have h6:=mul 98006 98005 98005 (by simp [assignments])
  have h7:=mul 98007 98006 98006 (by simp [assignments])
  have h8:=mul 98008 98007 98007 (by simp [assignments])
  have hT : t.indices 98008=exponent (order s) (s.indices 91010) := by
    simp only [h8,h7,h6,h5,h4,h3,h256,h1,hN,hL,exponent]
    ring
  have h9:=add 98009 98008 98002 (by simp [assignments])
  have h10:=mul 98010 0 0 (by simp [assignments])
  have h11:=mul 98011 98001 98010 (by simp [assignments])
  have hBits:=mul 4500 98011 98009 (by simp [assignments])
  refine ⟨hT,?_⟩
  simpa only [h11,h64,h10,hN,h9,hT,h1,requestedBits,Nat.mul_assoc] using hBits

theorem request_dominated (n L : ℕ) :
    NLALocalIterationRootMatchingPrecision.request n (exponent n L) ≤ requestedBits n L := by
  have hN : n ≤ n*n := Nat.le_mul_self n
  have hT : n*exponent n L ≤ n*n*exponent n L := Nat.mul_le_mul_right _ hN
  have h0 : 0 ≤ n*n*exponent n L := Nat.zero_le _
  unfold NLALocalIterationRootMatchingPrecision.request requestedBits
  nlinarith

theorem precision_floor (n L : ℕ) (hn : 0 < n) : 3*n+1 ≤ requestedBits n L :=
  (NLALocalIterationRootMatchingPrecision.request_floor n (exponent n L) hn).trans
    (request_dominated n L)

theorem dimension_le_exponent (n L : ℕ) (hn : 0 < n) : n ≤ exponent n L := by
  have hBase : n ≤ 256*n*(L+1) := by nlinarith
  exact hBase.trans (le_self_pow₀ (by omega) (by decide : (8:ℕ) ≠ 0))

theorem dimension_dyadic_bound (n L : ℕ) (hn : 0 < n) : (n:ℝ) ≤ (2:ℝ)^exponent n L := by
  have hPow : ∀ m : ℕ,m ≤ 2^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have hPositive : 0 < 2^m := by positivity
      omega
  have hN : n ≤ (2:ℕ)^exponent n L :=
    (dimension_le_exponent n L hn).trans (hPow _)
  exact_mod_cast hN

theorem precisionProgram_correct (s : MachineState) (hp : s.pc=0) :
    ∃ final,execute precisionProgram 13 s=some final ∧ Halted precisionProgram final ∧
      final.pc=13 ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      final.indices 98008=exponent (order s) (s.indices 91010) ∧
      final.indices 4500=requestedBits (order s) (s.indices 91010) ∧
      (∀ i,i ≠ 4500 → (i < 98000 ∨ 98012 ≤ i) → final.indices i=s.indices i) := by
  obtain ⟨he,hh,hpc⟩:=program_correct assignments s hp
  exact ⟨run assignments s,he,hh,hpc,run_memory assignments s,run_reals assignments s,
    (values s).1,(values s).2,index_frame s⟩

end NLALocalIterationRootPrecisionProgram
end
