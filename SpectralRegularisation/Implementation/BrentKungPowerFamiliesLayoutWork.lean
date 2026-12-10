module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesSetupWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungPowerFamiliesProgram

def cachePairs (e source mbase B : ℕ) : List (ℕ × ℕ) := [
  (10000,e),(10001,source),(10002,mbase),(10003,B),
  (10020,side e),(10021,side e*side e),(10022,side e+1),(10023,side e-1),
  (10024,stride e),(10025,stride e*(side e+1)),(10026,stride e*side e),
  (10030,babyBase e B),(10031,giantBase e B),(10032,transposeBase e B),
  (10033,laurentBase e B),(10034,workBase e B),(10035,giantGeneratorBase e B),
  (10050,1),(10051,2)]

def CacheValues (e source mbase B : ℕ) (s : MachineState) : Prop :=
  ∀ pair∈cachePairs e source mbase B,s.indices pair.1=pair.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem layout_values (e source mbase B : ℕ) (s : MachineState)
    (hE : s.indices 10000=e) (hSource : s.indices 10001=source)
    (hM : s.indices 10002=mbase) (hB : s.indices 10003=B)
    (hSide : s.indices 100=side e) (hSquare : s.indices 102=side e*side e) :
    CacheValues e source mbase B (run layoutAssignments s) ∧
      (run layoutAssignments s).indices 2600=e ∧
      (run layoutAssignments s).indices 2601=side e ∧
      (run layoutAssignments s).indices 2602=source ∧
      (run layoutAssignments s).indices 2603=mbase ∧
      (run layoutAssignments s).indices 2604=babyBase e B ∧
      (run layoutAssignments s).indices 2605=workBase e B := by
  generalize hFinal : run layoutAssignments s=ready
  have hKeep (r : ℕ) (hOut : ∀ a∈layoutAssignments,r≠destination a) : ready.indices r=s.indices r := by
    rw [←hFinal]
    exact run_index_outside layoutAssignments s r hOut
  have hRawE := (hKeep 10000 (by decide)).trans hE
  have hRawSource := (hKeep 10001 (by decide)).trans hSource
  have hRawM := (hKeep 10002 (by decide)).trans hM
  have hRawB := (hKeep 10003 (by decide)).trans hB
  have hRawSide := (hKeep 100 (by decide)).trans hSide
  have hRawSquare := (hKeep 102 (by decide)).trans hSquare
  have hSafe : NLANaturalIndexSSA.Safe layoutAssignments := by decide
  have hEquations := NLANaturalIndexSSA.run_equations layoutAssignments hSafe s
  rw [hFinal] at hEquations
  simp [layoutAssignments,List.forall_mem_cons,value,destination] at hEquations
  rcases hEquations with ⟨h7,hOne,hTwo,hK,hK2,hPlus,hMinus,hStride,hBW,hGW,hBaby,hGiant,hTranspose,hLaurent,
    hWork,hGenerator,hA0,hA1,hAS,hAM,hAT,hAB⟩
  simp_all [CacheValues,cachePairs,List.forall_mem_cons,Prod.fst,Prod.snd,
    babyBase,giantBase,transposeBase,laurentBase,workBase,giantGeneratorBase,stride,
    Nat.add_zero,Nat.zero_add,and_true,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem cache_bounds (e source mbase B : ℕ) :
    ∀ pair∈cachePairs e source mbase B,10000≤pair.1 ∧ pair.1≤10051 := by simp [cachePairs]

theorem CacheValues.transfer (e source mbase B : ℕ) {s t : MachineState}
    (h : CacheValues e source mbase B s)
    (hFrame : ∀ r,10000≤r → r≤10051 → t.indices r=s.indices r) : CacheValues e source mbase B t := by
  intro pair hp
  have hBounds := cache_bounds e source mbase B pair hp
  exact (hFrame pair.1 hBounds.1 hBounds.2).trans (h pair hp)

end NLABrentKungPowerFamiliesLayout
