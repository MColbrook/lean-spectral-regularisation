module

public import SpectralRegularisation.Implementation.RootBatchGatherPanelWork

@[expose] public section

/-! The primitive index comparison refers to the current scan label in
the physical score table and the free-slot counter in this same run. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation

structure RowContext (a s : MachineState) (j : ℕ) : Prop where
  stride : s.indices 130874=a.indices 130874
  inputL : srcL s=a.indices 130852+a.indices 130874*j
  inputR : srcR s=a.indices 130853+a.indices 130874*j
  outputL : destL s=a.indices 130857+a.indices 130874*(chosenIds a j).length
  outputR : destR s=a.indices 130858+a.indices 130874*(chosenIds a j).length
  flag : chosen s ↔ (chosenIds a j).length<a.indices 130851 ∧ flagWord a j=true
  one : s.indices 130862=1

theorem row_context {a s : MachineState} {j : ℕ} (ar : Arena a) (pr : Progress a j s)
    (current : s.indices 130861=j) (bound : j<a.indices 130850) : RowContext a s j := by
  have idx (i : ℕ) (lo : 130800 ≤ i) (hi : i<130880) (other : i≠130860) (cn : i≠130861) :
      s.indices i=a.indices i:=pr.metadata i ⟨lo,other,Or.inl hi⟩ cn
  have stride:=idx 130874 (by decide) (by decide) (by decide) (by decide)
  have al:=idx 130852 (by decide) (by decide) (by decide) (by decide)
  have br:=idx 130853 (by decide) (by decide) (by decide) (by decide)
  have lout:=idx 130857 (by decide) (by decide) (by decide) (by decide)
  have rout:=idx 130858 (by decide) (by decide) (by decide) (by decide)
  have src:=idx 130854 (by decide) (by decide) (by decide) (by decide)
  have m:=idx 130851 (by decide) (by decide) (by decide) (by decide)
  have two : s.indices 130863=2:=(idx 130863 (by decide) (by decide) (by decide) (by decide)).trans ar.two
  have before : a.indices 130854+2*j<a.indices 130857:=by have hh:=ar.scoresBefore;omega
  have beforeR : a.indices 130854+2*j<a.indices 130858:=by have hh:=ar.panelsDisjoint;omega
  have orig:=pr.memory (a.indices 130854+2*j) (Or.inl before) (Or.inl beforeR)
  refine ⟨stride,?_,?_,?_,?_,?_,(idx 130862 (by decide) (by decide) (by decide) (by decide)).trans ar.one⟩
  · simp only [srcL,al,stride,current]
  · simp only [srcR,br,stride,current]
  · simp only [destL,lout,stride,pr.counter]
  · simp only [destR,rout,stride,pr.counter]
  · simp only [chosen,room,marked,word,flagWord,pr.counter,m,pr.reals,src,two,current,orig,decide_eq_true_eq]

theorem row_space {a s : MachineState} {j : ℕ} (ar : Arena a) (c : RowContext a s j)
    (free : (chosenIds a j).length<a.indices 130851) (bound : j<a.indices 130850) :
    srcL s+s.indices 130874≤destL s ∧ srcR s+s.indices 130874≤destL s ∧ destL s+s.indices 130874≤destR s := by
  have kk:=Nat.mul_le_mul_left (a.indices 130874) (show (chosenIds a j).length+1≤a.indices 130851 by omega)
  have jj:=Nat.mul_le_mul_left (a.indices 130874) (show j+1≤a.indices 130850 by omega)
  rw [Nat.mul_add,Nat.mul_one] at jj kk
  rw [c.inputL,c.inputR,c.outputL,c.outputR,c.stride]
  obtain ⟨left,right,_,disjoint,_,_⟩:=ar
  omega

theorem changed_prefix {a s f : MachineState} {j : ℕ} (ar : Arena a) (pr : Progress a j s) (c : RowContext a s j)
    (bound : j<a.indices 130850) (free : (chosenIds a j).length<a.indices 130851)
    (write : StepMemory s f) :
    let ids:=chosenIds a j
    Panel f.memory a.memory (a.indices 130857) (a.indices 130852) (a.indices 130874) (ids++[j]) ∧
    Panel f.memory a.memory (a.indices 130858) (a.indices 130853) (a.indices 130874) (ids++[j]) ∧
    ∀ x,Copy.outside x (a.indices 130857) (a.indices 130874*a.indices 130851)→
      Copy.outside x (a.indices 130858) (a.indices 130874*a.indices 130851)→f.memory x=a.memory x := by
  let ids:=chosenIds a j
  let w:=a.indices 130874
  let l:=a.indices 130857
  let r:=a.indices 130858
  let m:=a.indices 130851
  have sep : l+w*m≤r:=ar.panelsDisjoint
  have cap : w*ids.length+w≤w*m:=by
    have h:=Nat.mul_le_mul_left w (show ids.length+1≤m from free)
    simpa only [Nat.mul_add,Nat.mul_one] using h
  have rwL := write.left
  have rwR := write.right
  have fr := write.memory
  rw [c.outputL,c.inputL,c.stride] at rwL
  rw [c.outputR,c.inputR,c.stride] at rwR
  rw [c.outputL,c.outputR,c.stride] at fr
  change ∀ x,Copy.outside x (l+w*ids.length) w→Copy.outside x (r+w*ids.length) w→_ at fr
  have source (src : ℕ) (safe : src+w*a.indices 130850≤l) (d : ℕ) (small : d<w) :
      s.memory (src+w*j+d)=a.memory (src+w*j+d):=by
    have h:=stride_bound w j (a.indices 130850) d bound small
    apply pr.memory <;> apply Or.inl <;> change src+w*j+d < _ <;> first | change src+w*j+d<l;omega | change src+w*j+d<r;omega
  refine ⟨panel_append _ _ _ l _ w j ids pr.left ?_ ?_,panel_append _ _ _ r _ w j ids pr.right ?_ ?_,?_⟩
  · intro k hk d hd
    have h:=stride_bound w k ids.length d hk hd
    exact fr _ (Or.inl (by omega)) (Or.inl (by omega))
  · intro d hd
    exact (rwL d hd).trans (source _ ar.leftBefore d hd)
  · intro k hk d hd
    have h:=stride_bound w k ids.length d hk hd
    exact fr _ (Or.inr (by omega)) (Or.inl (by omega))
  · intro d hd
    exact (rwR d hd).trans (source _ ar.rightBefore d hd)
  · intro x hl hr
    change Copy.outside x l (w*m) at hl
    change Copy.outside x r (w*m) at hr
    exact (fr x (by unfold Copy.outside at *;omega) (by unfold Copy.outside at *;omega)).trans (pr.memory _ hl hr)

end NLARootBatch.Gather
end
