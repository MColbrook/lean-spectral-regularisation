module

public import SpectralRegularisation.Implementation.RootBatchDirectoryContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed

theorem directory_clock_le (q : ℕ→ℕ) (B : ℕ) (bounded : ∀ x∈groupNaturalFields,q x.1≤B) :
    (groupNaturalFields.map (fieldClock q)).sum≤15*(11*Nat.clog 2 (B+1)+17) :=by
  have step (xs : List (ℕ×ℕ)) (h : ∀ x∈xs,q x.1≤B) :
      (xs.map (fieldClock q)).sum≤xs.length*(11*Nat.clog 2 (B+1)+17) :=by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have le:=Nat.clog_mono_right 2 (Nat.add_le_add_right (h x (by simp)) 1)
      have tail:=ih (fun y hy=>h y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,fieldClock];omega
  exact step groupNaturalFields bounded

theorem SelectedGroup.clock_bound (G : SelectedGroup) (r : ℕ) (rank : G.rank≤G.size) (pos : 1≤G.levelBits) :
    G.clock r≤400*(r+1)^2+3000*((G.size+G.height)*G.levelBits) :=by
  have one : G.size≤G.size*G.levelBits:=by simpa using Nat.mul_le_mul_left G.size pos
  have two : G.height≤G.height*G.levelBits:=by simpa using Nat.mul_le_mul_left G.height pos
  have scaled:=Nat.mul_le_mul_right G.levelBits rank
  unfold SelectedGroup.clock
  nlinarith only [one,two,rank,scaled,Nat.zero_le (r*r),Nat.zero_le r,Nat.zero_le (G.size*G.levelBits),Nat.zero_le (G.height*G.levelBits)]

/-- The decoded address magnitude is explicit. Once resident addresses have
a source bound B, all groups pay one logarithm for each of their 15 index
fields. The remaining charge is the numerator and dyadic triangular work. -/
theorem scheduled_clock_total {k : ℕ} (groups : Fin k→SelectedGroup) (r B : ℕ) (q : Fin k→ℕ→ℕ)
    (bound : ∀ g,∀ x∈groupNaturalFields, q g x.1≤B)
    (rank : ∀ g,(groups g).rank≤(groups g).size) (pos : ∀ g,1≤(groups g).levelBits) :
    (∑ g : Fin k,((groupNaturalFields.map (fieldClock (q g))).sum+43+(groups g).clock r))≤
      k*(15*(11*Nat.clog 2 (B+1)+17)+43+400*(r+1)^2)+
      3000*(∑ g : Fin k,((groups g).size+(groups g).height)*(groups g).levelBits) := by
  calc
    _ ≤ ∑ g : Fin k,((15*(11*Nat.clog 2 (B+1)+17)+43+400*(r+1)^2)+
          3000*(((groups g).size+(groups g).height)*(groups g).levelBits)) := by
      apply Finset.sum_le_sum;intro g _
      have dc:=directory_clock_le (q g) B (bound g)
      have gc:=(groups g).clock_bound r (rank g) (pos g)
      omega
    _ = _:=by rw [Finset.sum_add_distrib,Finset.mul_sum];simp
end NLARootBatch.Packed
end
