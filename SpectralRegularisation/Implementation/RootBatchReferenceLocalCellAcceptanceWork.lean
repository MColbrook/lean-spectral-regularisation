module

public import SpectralRegularisation.Implementation.RootBatchReferenceAcceptedCellsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

theorem far_descends (z x:ℂ) (h:ℕ) (parent:far z x h):far z x (h+1):=by
  let w:=cellWidth h
  let c:=cellCenter w (sourceKey w x)
  let v:=cellWidth (h+1)
  let e:=cellCenter v (sourceKey v x)
  have hw:0<w:=cell_width_positive h
  have hv:0<v:=cell_width_positive (h+1)
  have half:v=w/2:=cell_width_split h
  have big:8*w<‖z-c‖:=parent
  have b:‖x-c‖≤w:=source_inside_disk w x hw
  have t:‖x-e‖≤v:=source_inside_disk v x hv
  have rev:‖e-x‖≤v:=by rw [norm_sub_rev];exact t
  have len:=norm_via z e x
  have rr:=norm_via z x c
  change 8*v<‖z-e‖;linarith

theorem far_at_later {z x:ℂ} {a b:ℕ} (le:a≤b) (earlier:far z x a):far z x b:=by
  induction b,le using Nat.le_induction with
  | base=>exact earlier
  | succ n _ ih=>exact far_descends z x n ih

theorem local_cell_acceptance {z x:ℂ} {T h:ℕ}:
    firstFar z x T=some h ↔ h≤T ∧ far z x h ∧ (h=0 ∨ ¬far z x (h-1)):=by
  constructor
  · intro yes
    obtain ⟨fit,ff,earlier⟩:=first_far_some yes
    refine ⟨fit,ff,?_⟩;by_cases zero:h=0
    · exact Or.inl zero
    · exact Or.inr (earlier _ (by omega))
  · rintro ⟨fit,ff,early⟩
    apply first_far_of_first fit ff
    intro j lt before
    rcases early with eq|near
    · omega
    · exact near (far_at_later (by omega) before)

theorem local_key_acceptance {n:ℕ} (x:Fin n→ℂ) (z:ℂ) (T h:ℕ) (i:Fin n):
    sourceKey (cellWidth h) (x i)∈acceptedKeys x z T h ↔
      h≤T ∧ far z (x i) h ∧ (h=0 ∨ ¬far z (x i) (h-1)):=by
  rw [accepted_key_iff,local_cell_acceptance]
end NLARootBatch.MomentGeometry
end
