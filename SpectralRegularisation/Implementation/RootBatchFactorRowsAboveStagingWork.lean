module

public import SpectralRegularisation.Implementation.RootBatchImmutableFactorCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.TriangularPreparation
 NLARootBatch.FinalQ NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups
theorem ReferenceFactorDirectory.above_old_buffer {n:ℕ}{lv:Fin n→ℕ}{X W Q R U V:CMatrix n}{s f:MachineState}
    {q:Bool→ℕ→ℕ}{raw:Bool→ℕ→ℕ→ℂ}(h:ReferenceFactorDirectory lv X W s Q R U V q raw)
    (ports:∀i∈factorAddressPorts,f.indices i=s.indices i)(up:s.indices 31≤f.indices 31)
    (words:∀i,s.indices 183040 ≤ i → i < s.indices 31 → f.memory i=s.memory i):ReferenceFactorDirectory lv X W f Q R U V q raw:=by
  have R:=ports 183040 (by decide)
  have L:=ports 183041 (by decide)
  have N:=ports 180012 (by decide)
  have Z:=ports 183049 (by decide)
  have same(side:Bool):f.indices (descriptorArenaPort side)=s.indices (descriptorArenaPort side):=ports _ (by cases side <;> decide)
  have endpoint(side:Bool):tailAddress side f=tailAddress side s:=by unfold tailAddress;rw [same,N]
  have lower(side:Bool):s.indices 183040≤s.indices (descriptorArenaPort side):=by
    cases side
    · exact le_rfl
    · change s.indices 183040≤s.indices 183041;rw [h.separated];omega
  have lowerZ:s.indices 183040≤s.indices 183049:=by
    have limit:=h.tailLives false;change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at limit;omega
  refine ⟨h.right,h.left,?_,?_,h.basis,h.unused,N.trans h.count,(ports _ (by decide)).trans h.dimension,?_,?_,?_,Z.symm ▸ h.frontier.trans up,?_⟩
  · intro side g;rw [same,Z]
    obtain ⟨width,bits,ent⟩:=h.panels side g
    refine ⟨width,bits,ent.transport_owned up ?_ ?_⟩
    · intro i hi
      apply words
      · have v:=lower side;omega
      · have maxoff:∀j∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst,j<21:=by decide +kernel
        have off:=maxoff i hi;have rg:g.val<s.indices 180012:=lt_of_lt_of_eq g.isLt h.count.symm
        have tl:=h.tailLives side;unfold tailAddress at tl;have endw:=h.frontier;omega
    · intro i lo hi;exact words i (lowerZ.trans lo) hi
  · intro side;rw [endpoint,Z]
    apply (h.tails side).transport le_rfl
    · intro i hi
      have low:=lower side;have top:=h.tailLives side;have hiTop:=h.frontier;unfold tailAddress at top ⊢
      exact words _ (by omega) (by omega)
    · intro b j hj
      have fix:=(h.fresh side b).1;have high:=(h.tails side).columns b;have cap:=h.frontier
      exact words _ (by omega) (by omega)
    · intro b i hi
      have fix:=(h.fresh side b).2;have high:=(h.tails side).biases b;have cap:=h.frontier
      exact words _ (by omega) (by omega)
  · rw [L,R,N];exact h.separated
  · rw [ports _ (by decide),R];exact h.metadata
  · intro side;rw [endpoint,Z];exact h.tailLives side
  · intro side b;rw [R,N];exact h.fresh side b
end NLARootBatch.ReferenceStarter
end
