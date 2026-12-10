module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingLoop
open DeterministicSpectralRegularisation
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingCached
open NLAQuotientPolynomialPackingInvariant NLAQuotientPolynomialPackingBody

def packingClock (m b : ℕ) : ℕ := 32*m*b+m*(11*b+19)+32

theorem loop_execution (m b source output : ℕ) (initial s : MachineState)
    (hp : s.pc=address 2) (hsep : source+2*m*b ≤ output)
    (h : RunInvariant m b source output initial 0 s) :
    ∃ticks final,execute packingProgram ticks s=some final ∧ final.pc=address 7 ∧
      RunInvariant m b source output initial m final ∧ ticks ≤ m*(11*b+19)+1 := by
  let Inv:=fun q u=>RunInvariant m b source output initial q u
  have hBody : ∀(q : ℕ)(u : MachineState),q<m → u.pc=address 2 →
      u.indices 66104=q → u.indices 66100=m → u.indices 66191=1 → Inv q u →
      ∃ticks final,execute packingProgram ticks {u with pc:=address 3}=some final ∧
        ticks ≤ 11*b+17 ∧ final.pc=address 6 ∧ final.indices 66104=q ∧
        final.indices 66100=m ∧ final.indices 66191=1 ∧
        Inv (q+1) (countedLoopBump final 66104 66191 (address 2)) := by
    intro q u hq _ _ _ _ hu
    exact body_execution m b source output q initial {u with pc:=address 3} rfl hq hsep
      (pc_invariant m b source output q (address 3) initial u hu)
  obtain ⟨ticks,final,he,hpc,_hc,_hl,_ho,hfin,ht⟩:=
    countedLoop_execution packingProgram 66104 66100 66191 (address 2) (address 3) (address 6) (address 7)
      m (11*b+17) (by decide) (by decide) guard_instruction bump_instruction Inv hBody m 0 s
        (by omega) hp h.cached.counter_eq h.cached.rows_eq h.cached.one_eq h
  have hFinal : RunInvariant m b source output initial m final :=
    ⟨cached_transfer _ _ _ _ _ {final with pc:=address 2} final hfin.cached (fun _ _=>rfl),
      hfin.upper,hfin.values,hfin.memoryFrame,hfin.indexFrame,hfin.realFrame⟩
  exact ⟨ticks,final,he,hpc,hFinal,by simpa only [Nat.add_assoc] using ht⟩

theorem packingClock_le_all (m b : ℕ) : packingClock m b ≤ 100*(m+1)*(b+1) := by
  unfold packingClock
  nlinarith

theorem packingClock_le_volume (m b : ℕ) (hm : 0<m) (hb : 0<b) :
    packingClock m b ≤ 100*m*b := by
  have hmb : 1 ≤ m*b := by nlinarith
  have hmmb : m ≤ m*b := by nlinarith
  unfold packingClock
  nlinarith

end NLAQuotientPolynomialPackingLoop
