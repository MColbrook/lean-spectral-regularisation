module

public import SpectralRegularisation.Implementation.AdjugateMinorInvariantWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorProgress
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorCache NLAAdjugateMinorControl
open NLAAdjugateMinorAlgebra NLAAdjugateMinorRow NLAAdjugateMinorInvariant

def bumpedState (s : MachineState) : MachineState := countedLoopBump s 52006 52099 (address 1)

theorem bump_execute (s : MachineState) (hp : s.pc=address 9) :
 execute batchProgram 1 s=some (bumpedState s) := by
 simp [execute,step,hp,bump_instruction,bumpedState,countedLoopBump]

theorem bump_cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 Cached k source output deletedRow deletedCol (row+1) (bumpedState s) := by
 constructor <;> simp [bumpedState,countedLoopBump,h.order,h.minorOrder,h.sourceBase,h.outputBase,
  h.deletedRow,h.deletedCol,h.counter,h.zero,h.one,h.two]

theorem row_step (k source output deletedRow deletedCol row : ℕ)
 (initial s : MachineState) (hp : s.pc=address 2)
 (h : Invariant k source output deletedRow deletedCol initial row s)
 (hk : 0<k) (hdR : deletedRow<k) (hdC : deletedCol<k) (hr : row<k-1)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute batchProgram ticks s=some final ∧ final.pc=address 1 ∧
 ticks ≤ 12*(k-1)+41 ∧ Invariant k source output deletedRow deletedCol initial (row+1) final := by
 obtain ⟨ticks,u,he,hpc,ht,hcu,hwords,hframe,hi,hrl⟩:=
  row_execute k source output deletedRow deletedCol row s hp h.cached hk hdR hdC hr hSep
 have hb:=bump_execute u hpc
 have hex : execute batchProgram (ticks+1) s=some (bumpedState u) := by
  rw [execute_add,he,Option.bind_some]
  exact hb
 refine ⟨ticks+1,bumpedState u,hex,rfl,by omega,?_,?_,?_,?_,?_⟩
 · exact bump_cached k source output deletedRow deletedCol row u hcu
 · intro a ha b hB
   have har : a ≤ row := by omega
   rcases lt_or_eq_of_le har with hA|hA
   · have hend:=previous_entry_before_row (k-1) output a b row hA hB
     have h0:=hframe (output+2*(a*(k-1)+b)) (Or.inl (by omega))
     have h1:=hframe (output+2*(a*(k-1)+b)+1) (Or.inl hend)
     have hc : readComplex u.memory output (a*(k-1)+b)=readComplex s.memory output (a*(k-1)+b) :=
      Complex.ext h0 h1
     exact hc.trans (h.completed a hA b hB)
   · subst a
     have hw:=hwords b hB
     have hw' : readComplex u.memory output (row*(k-1)+b)=
      readComplex s.memory source (skipIndex deletedRow row*k+skipIndex deletedCol b) := by
      simpa only [readComplex_shift] using hw
     exact hw'.trans (input_minor_words k source output deletedRow deletedCol row initial s h
      hk hdR hdC hSep row b hr hB)
 · intro x hx
   have hx' : x<output ∨ output+2*(row*(k-1)+(k-1)) ≤ x := by
    simpa only [Nat.add_mul,Nat.one_mul] using hx
   exact (hframe x (by omega)).trans (h.memoryFrame x (by omega))
 · intro i hI
   have hbI : (bumpedState u).indices i=u.indices i := by
    simp [bumpedState,countedLoopBump,show i≠52006 by omega]
   exact hbI.trans ((hi i hI).trans (h.indexFrame i hI))
 · intro i hI
   exact (hrl i hI).trans (h.realFrame i hI)

end NLAAdjugateMinorProgress
end
