module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldLoop
open DeterministicSpectralRegularisation
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldCached
open NLAQuotientPolynomialFoldInvariant NLAQuotientPolynomialFoldBody

def foldClock (L D : ℕ) : ℕ := L*(18*D+18)+23

theorem loop_execution (L D source output : ℕ) (initial s : MachineState)
    (hp : s.pc=address 1) (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source)
    (h : RunInvariant L D source output initial 0 s) :
    ∃ticks final,execute foldProgram ticks s=some final ∧ final.pc=address 6 ∧
      RunInvariant L D source output initial L final ∧ ticks ≤ L*(18*D+18)+1 := by
  let Inv:=fun q u=>RunInvariant L D source output initial q u
  have hBody : ∀(q : ℕ)(u : MachineState),q<L → u.pc=address 1 →
      u.indices 67104=q → u.indices 67100=L → u.indices 67191=1 → Inv q u →
      ∃ticks final,execute foldProgram ticks {u with pc:=address 2}=some final ∧
        ticks ≤ 18*D+16 ∧ final.pc=address 5 ∧ final.indices 67104=q ∧
        final.indices 67100=L ∧ final.indices 67191=1 ∧
        Inv (q+1) (countedLoopBump final 67104 67191 (address 1)) := by
    intro q u hq _ _ _ _ hu
    exact body_execution L D source output q initial {u with pc:=address 2} rfl hq hsep
      (pc_invariant L D source output q (address 2) initial u hu)
  obtain ⟨ticks,final,he,hpc,_hc,_hl,_ho,hfin,ht⟩:=
    countedLoop_execution foldProgram 67104 67100 67191 (address 1) (address 2) (address 5) (address 6)
      L (18*D+16) (by decide) (by decide) guard_instruction bump_instruction Inv hBody L 0 s
        (by omega) hp h.cached.counter_eq h.cached.length_eq h.cached.one_eq h
  have hFinal : RunInvariant L D source output initial L final :=
    ⟨cached_transfer _ _ _ _ _ {final with pc:=address 1} final hfin.cached (fun _ _=>rfl),
      hfin.upper,hfin.values,hfin.memoryFrame,hfin.indexFrame,hfin.realFrame⟩
  exact ⟨ticks,final,he,hpc,hFinal,by simpa only [Nat.add_assoc] using ht⟩

theorem foldClock_le_all (L D : ℕ) : foldClock L D ≤ 60*(L+1)*(D+1) := by
  unfold foldClock
  nlinarith

theorem foldClock_le_rows (L D : ℕ) (hL : 0<L) : foldClock L D ≤ 60*L*(D+1) := by
  unfold foldClock
  nlinarith

theorem foldClock_le_volume (L D : ℕ) (hL : 0<L) (hD : 0<D) : foldClock L D ≤ 60*L*D := by
  have hLD : 1 ≤ L*D := by nlinarith
  have hLLD : L ≤ L*D := by nlinarith
  unfold foldClock
  nlinarith

end NLAQuotientPolynomialFoldLoop
