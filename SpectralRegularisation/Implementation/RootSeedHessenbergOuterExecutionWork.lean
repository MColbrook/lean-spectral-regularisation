module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterReadyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

theorem outer_loop_correct {n : ℕ} (s : MachineState) (hr : OuterReady n s)
    (hpc : s.pc=6) (ha : s.indices 21<n) :
    ∃k t f, execute outerProgram t s=some f ∧ Halted outerProgram f ∧
      t ≤ k*(180*n+7*s.indices 18+231) ∧
      k ≤ outerRank n (s.indices 19) (s.indices 21) ∧ PairTrace n k s f := by
  have aux : ∀m, ∀s : MachineState, outerRank n (s.indices 19) (s.indices 21)=m →
      OuterReady n s → s.pc=6 → s.indices 21<n →
      ∃k t f, execute outerProgram t s=some f ∧ Halted outerProgram f ∧
        t ≤ k*(180*n+7*s.indices 18+231) ∧ k ≤ m ∧ PairTrace n k s f := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm hr hpc ha
      let p : Fin n:=⟨s.indices 19+1,by have h:=hr.target_lower;omega⟩
      let q : Fin n:=⟨s.indices 21,ha⟩
      let col : Fin n:=⟨s.indices 19,by have h:=hr.target_lower;omega⟩
      have hp : s.indices 20=p.val:=hr.first
      have hq : s.indices 21=q.val:=rfl
      have hcol : s.indices 19=col.val:=rfl
      have hpq : p ≠ q := by intro he;have hv:=congrArg Fin.val he;have h:=hr.target_lower;dsimp [p,q] at hv;omega
      have hci : col ≠ p := by intro he;have hv:=congrArg Fin.val he;dsimp [col,p] at hv;omega
      have hcj : col ≠ q := by intro he;have hv:=congrArg Fin.val he;have h:=hr.target_lower;dsimp [col,q] at hv;omega
      obtain ⟨t,u,he,hs,ht,ho⟩:=stepProgram_in_caller_fixed outerBefore outerAfter (.copy 0 0 outerAfterBase)
        s hr.count hpc p q col hp hq hcol hpq hci hcj hr.hu hr.hv hr.uv
      have he' : execute outerProgram t s=some u:=he
      have hs' : outerProgram[u.pc]?=some (.copy 0 0 outerAfterBase):=hs
      let z : MachineState:={u with pc:=outerAfterBase}
      have heR:=outer_return_execute u hs'
      have hOne : z.indices 48600=1:=(ho.indices 48600 (by omega)).trans hr.one
      have hTwo : z.indices 48601=2:=(ho.indices 48601 (by omega)).trans hr.two
      have heC:=outer_control_execute z rfl hOne hTwo
      let v:=outerControlState z
      have heFirst : execute outerProgram (t+1+outerControlTicks z) s=some v := by
        simpa only [Nat.add_assoc] using NLARootComplexPairMix.execute_join he' (NLARootComplexPairMix.execute_join heR heC)
      have hct:=outer_control_ticks_bound z
      have hFirst : t+1+outerControlTicks z ≤ 180*n+7*s.indices 18+231:=by omega
      have hd:=outer_ready_after hr ha ho
      have hSmall : outerRank n (v.indices 19) (v.indices 21)<m := by rw [←hm];exact hd.2.1
      rcases hd.2.2 with ⟨hVPC,hVA⟩|⟨hVPC,hEnd⟩
      · obtain ⟨k,r,f,heRest,hh,htr,hkr,hTrace⟩:=ih _ hSmall v rfl hd.1 hVPC hVA
        have hFrame:=outer_control_frame z
        have hBits : v.indices 18=s.indices 18 :=
          (hFrame.2.2 18 (by decide) (by decide) (by decide)).trans ho.bits
        have htr' : r ≤ k*(180*n+7*s.indices 18+231):=by simpa only [hBits] using htr
        refine ⟨k+1,t+1+outerControlTicks z+r,f,NLARootComplexPairMix.execute_join heFirst heRest,hh,?_,by omega,?_⟩
        · calc
            t+1+outerControlTicks z+r ≤ (180*n+7*s.indices 18+231)+k*(180*n+7*s.indices 18+231) :=
              Nat.add_le_add hFirst htr'
            _=(k+1)*(180*n+7*s.indices 18+231):=by ring
        · exact ⟨u,p,q,col,hr,hp,hq,hcol,hpq,hci,hcj,ho,hTrace⟩
      · have hh : Halted outerProgram v := by
          exact (congrArg (fun pc => outerProgram[pc]?) hVPC).trans outerProgram_control.2.2.2.2.2.2
        have hPos : 0<m := by
          have h:=outer_position_bound hr.target_lower hr.target_upper
          unfold outerRank at hm
          omega
        refine ⟨1,t+1+outerControlTicks z,v,heFirst,hh,?_,by omega,?_⟩
        · simpa only [Nat.one_mul] using hFirst
        · exact ⟨u,p,q,col,hr,hp,hq,hcol,hpq,hci,hcj,ho,rfl,hEnd⟩
  exact aux _ s rfl hr hpc ha

theorem outerProgram_correct (s : MachineState) (hpc : s.pc=0) (hn : 2 ≤ s.indices 0)
    (hHU : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16)
    (hHV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17)
    (hUV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 16 ∨
      s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17) :
    ∃k t f, execute outerProgram t s=some f ∧ Halted outerProgram f ∧
      t ≤ 6+s.indices 0*s.indices 0*(180*s.indices 0+7*s.indices 18+231) ∧
      k<s.indices 0*s.indices 0 ∧ PairTrace (s.indices 0) k (outerInitialState s) f := by
  have heI:=outer_initial_execute s hpc
  have hr:=outer_ready_initial s hn hHU hHV hUV
  obtain ⟨h0,h15,h16,h17,h18,h19,h20,h21,hOne,hTwo⟩:=outer_initial_values s
  have hN : 4 ≤ s.indices 0*s.indices 0:=Nat.mul_le_mul hn hn
  by_cases hlarge : 2<s.indices 0
  · have hpcI : (outerInitialState s).pc=6 := by simp [outerInitialState,hlarge]
    obtain ⟨k,t,f,he,hh,ht,hk,hTrace⟩:=outer_loop_correct (outerInitialState s) hr hpcI
      (by simpa only [h21] using hlarge)
    have hkN : k ≤ s.indices 0*s.indices 0-2 := by
      simpa only [h19,h21,outerRank,Nat.zero_mul,Nat.zero_add] using hk
    have hk' : k<s.indices 0*s.indices 0 := by omega
    have ht' : t ≤ k*(180*s.indices 0+7*s.indices 18+231):=by simpa only [h18] using ht
    refine ⟨k,6+t,f,NLARootComplexPairMix.execute_join heI he,hh,?_,hk',hTrace⟩
    exact Nat.add_le_add_left (le_trans ht' (Nat.mul_le_mul_right _ (Nat.le_of_lt hk'))) 6
  · have hpcI : (outerInitialState s).pc=outerHaltPc := by simp [outerInitialState,hlarge]
    have hh : Halted outerProgram (outerInitialState s) := by
      exact (congrArg (fun pc => outerProgram[pc]?) hpcI).trans outerProgram_control.2.2.2.2.2.2
    refine ⟨0,6,outerInitialState s,heI,hh,by omega,by omega,rfl,?_⟩
    rw [h19]
    omega

end NLARootSeedHessenbergPair
end
