module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

structure OuterFrame (n : ℕ) (s f : MachineState) : Prop where
  count : f.indices 0=s.indices 0
  hbase : f.indices 15=s.indices 15
  ubase : f.indices 16=s.indices 16
  vbase : f.indices 17=s.indices 17
  bits : f.indices 18=s.indices 18
  outside : ∀address,
    (address<s.indices 15 ∨ s.indices 15+2*(n*n) ≤ address) →
    (address<s.indices 16 ∨ s.indices 16+2*(n*n) ≤ address) →
    (address<s.indices 17 ∨ s.indices 17+2*(n*n) ≤ address) → f.memory address=s.memory address
  indices : ∀i, 48602 ≤ i → f.indices i=s.indices i
  reals : ∀r, 88 ≤ r → f.registers r=s.registers r

theorem OuterFrame.trans {n : ℕ} {s u f : MachineState} (h : OuterFrame n s u) (g : OuterFrame n u f) :
    OuterFrame n s f := by
  constructor
  · exact g.count.trans h.count
  · exact g.hbase.trans h.hbase
  · exact g.ubase.trans h.ubase
  · exact g.vbase.trans h.vbase
  · exact g.bits.trans h.bits
  · intro address hH hU hV
    exact (g.outside address (by simpa only [h.hbase] using hH)
      (by simpa only [h.ubase] using hU) (by simpa only [h.vbase] using hV)).trans
        (h.outside address hH hU hV)
  · intro i hi
    exact (g.indices i hi).trans (h.indices i hi)
  · intro r hr
    exact (g.reals r hr).trans (h.reals r hr)

theorem outer_initial_full_frame (n : ℕ) (s : MachineState) : OuterFrame n s (outerInitialState s) := by
  obtain ⟨h0,h15,h16,h17,h18,h19,h20,h21,hOne,hTwo⟩:=outer_initial_values s
  have hf:=outer_initial_frame s
  exact ⟨h0,h15,h16,h17,h18,fun _ _ _ _ => congrFun hf.1 _,hf.2.2,
    fun r _ => congrFun hf.2.1 r⟩

theorem pair_trace_frame {n k : ℕ} {s f : MachineState} (ht : PairTrace n k s f) : OuterFrame n s f := by
  induction k generalizing s f with
  | zero =>
    obtain ⟨rfl,hEnd⟩:=ht
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,p,q,col,hr,hp,hq,hcol,hpq,hci,hcj,ho,hRest⟩:=ht
    let z : MachineState:={u with pc:=outerAfterBase}
    let v:=outerControlState z
    have hf:=outer_control_frame z
    have hBaseH : v.indices 15=s.indices 15 :=
      (hf.2.2 15 (by decide) (by decide) (by decide)).trans ho.hbase
    have hBaseU : v.indices 16=s.indices 16 :=
      (hf.2.2 16 (by decide) (by decide) (by decide)).trans ho.ubase
    have hBaseV : v.indices 17=s.indices 17 :=
      (hf.2.2 17 (by decide) (by decide) (by decide)).trans ho.vbase
    have hRec : OuterFrame n v f:=ih hRest
    constructor
    · exact hRec.count.trans ((hf.2.2 0 (by decide) (by decide) (by decide)).trans (ho.count.trans hr.count.symm))
    · exact hRec.hbase.trans hBaseH
    · exact hRec.ubase.trans hBaseU
    · exact hRec.vbase.trans hBaseV
    · exact hRec.bits.trans ((hf.2.2 18 (by decide) (by decide) (by decide)).trans ho.bits)
    · intro address hH hU hV
      have hm:=hRec.outside address (by simpa only [hBaseH] using hH)
        (by simpa only [hBaseU] using hU) (by simpa only [hBaseV] using hV)
      exact hm.trans ((congrFun hf.1 address).trans (ho.outside address hH hU hV))
    · intro i hi
      exact (hRec.indices i hi).trans ((hf.2.2 i (by omega) (by omega) (by omega)).trans
        (ho.indices i (by omega)))
    · intro r hr
      exact (hRec.reals r hr).trans ((congrFun hf.2.1 r).trans (ho.reals r hr))

end NLARootSeedHessenbergPair
end
