module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLoadSpatialResidentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed

theorem spatial_record_field_bound {ptr floor top N b rows cols rlist clist inv:ℕ}{cp bp:Bool→ℕ}
    {M:Bool→ℕ→ℕ→ℝ}{mem:ℕ→ℝ}(saved:SavedGramCell ptr floor top N b rows cols rlist clist inv cp bp M mem)
    (inverse:inv≤top):
    ∀x∈liveCellFields,savedGramNumber rlist rows clist cols inv cp bp x.1≤top:=by
  have rq:=saved.rowLive;have cq:=saved.colLive
  have rp:=saved.colEnd false;have ip:=saved.colEnd true
  have rb:=saved.biasEnd false;have ib:=saved.biasEnd true
  intro x hx;simp only [liveCellFields,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [savedGramNumber] <;>omega

theorem bounded_field_clock (xs:List (ℕ×ℕ))(q:ℕ→ℕ)(cap:ℕ)(bound:∀x∈xs,q x.1≤cap):
    (xs.map (fieldClock q)).sum≤xs.length*(11*Nat.clog 2 (cap+1)+17):=by
  induction xs with
  | nil=>simp
  | cons x rest ih=>
    have e:=Nat.clog_mono_right 2 (Nat.add_le_add_right (bound x (by simp)) 1)
    have tail:=ih (fun y hy=>bound y (by simp [hy]))
    change (11*Nat.clog 2 (q x.1+1)+17)+(rest.map (fieldClock q)).sum≤(rest.length+1)*(11*Nat.clog 2 (cap+1)+17)
    rw [Nat.add_mul,Nat.one_mul];omega

theorem load_spatial_resident_frontier (side:Bool)(a:MachineState)(pc:a.pc=0)
    {floor N b rows cols rlist clist inv:ℕ}{cp bp:Bool→ℕ}{M:Bool→ℕ→ℕ→ℝ}
    (saved:SavedGramCell (recordOf side a) floor (a.indices 31) N b rows cols rlist clist inv cp bp M a.memory)
    (liveMap:inv≤a.indices 31)
    (bits:a.indices 187463=b)(mesh:a.registers 187464=groupMesh b)(shift:a.registers 187465=(groupMantissa b:ℝ))
    (radix:a.registers 187466=((2^(26*b):ℕ):ℝ)):
    ∃t f,execute (loadSpatialResident side) t a=some f ∧ Halted (loadSpatialResident side) f ∧
      t≤99*Nat.clog 2 (a.indices 31+1)+172 ∧ ResidentR f N b rows cols M ∧
      f.indices 190480=rlist ∧ f.indices 190482=clist ∧ f.indices 191000=inv ∧
      f.memory=a.memory ∧ f.indices 31=a.indices 31 ∧
      (∀ i,178000≤ i → i∉[190480,190482,191000,190527,190528,190529] → f.indices i=a.indices i) ∧
      (∀ i,178000≤ i → f.registers i=a.registers i):=by
  obtain ⟨t,f,ex,hh,time,ready,a1,a2,a3,ram,ft,ix,re⟩:=load_spatial_resident side a pc saved bits mesh shift radix
  have charge:=bounded_field_clock liveCellFields _ (a.indices 31) (spatial_record_field_bound saved liveMap)
  change _≤9*(11*Nat.clog 2 (a.indices 31+1)+17) at charge
  exact ⟨t,f,ex,hh,by omega,ready,a1,a2,a3,ram,ft,ix,re⟩

end NLARootBatch.MomentConstruction
end
