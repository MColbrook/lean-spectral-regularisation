module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesInitializationWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesGeometry
open NLABrentKungPowerFamiliesProgram

theorem side_positive (e : ℕ) : 0<side e := by
  exact pow_pos (by decide) _

theorem baby_end (e B : ℕ) :
    babyBase e B+NLABrentKungPowerTableProgram.tableWords e (side e)=giantBase e B := rfl

theorem giant_end (e B : ℕ) :
    giantBase e B+NLABrentKungPowerTableProgram.tableWords e (side e-1)=transposeBase e B := by
  have hSide := side_positive e
  simp only [NLABrentKungPowerTableProgram.tableWords,Nat.sub_add_cancel (by omega : 1≤side e)]
  rfl

theorem transpose_end (e B : ℕ) : transposeBase e B+2*(side e)*e=laurentBase e B := by
  unfold laurentBase stride
  ring

theorem laurent_end (e B : ℕ) :
    laurentBase e B+NLABrentKungLaurentTableProgram.tableWords e (side e)=workBase e B := rfl

theorem base_chain (e B : ℕ) : B≤giantBase e B ∧ giantBase e B≤transposeBase e B ∧
    transposeBase e B≤laurentBase e B ∧ laurentBase e B≤workBase e B := by
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem workBase_ge (e B : ℕ) : B≤workBase e B := by
  obtain ⟨h1,h2,h3,h4⟩ := base_chain e B
  omega

theorem power_workspace_le (radix e B : ℕ) :
    NLABrentKungModularProductProgram.workspaceEnd radix e (workBase e B)≤workspaceEnd radix e B := by
  unfold NLABrentKungModularProductProgram.workspaceEnd workspaceEnd NLABrentKungRawLaurentRowArena.arenaEnd
  nlinarith

theorem workspaceEnd_ge (radix e B : ℕ) : workBase e B≤workspaceEnd radix e B := Nat.le_add_right _ _

theorem transpose_source_gap (e B : ℕ) :
    babyBase e B+2*e*(side e+1)≤transposeBase e B := by
  change giantBase e B≤transposeBase e B
  exact (base_chain e B).2.1

theorem generator_is_last_baby_row (e B : ℕ) :
    giantGeneratorBase e B=NLABrentKungPowerTableData.rowBase e (babyBase e B) (side e) := rfl

theorem generator_span_in_baby (e B : ℕ) : giantGeneratorBase e B+2*e≤giantBase e B := by
  unfold giantGeneratorBase giantBase stride
  simp only [Nat.mul_add,Nat.mul_one]
  omega

end NLABrentKungPowerFamiliesGeometry
