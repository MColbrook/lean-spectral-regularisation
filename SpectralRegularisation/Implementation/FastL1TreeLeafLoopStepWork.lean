module

public import SpectralRegularisation.Implementation.FastL1TreeLeafLoopDataWork
public import SpectralRegularisation.Implementation.FastL1TreeBoundaryCallerWork

@[expose] public section

/-! One actual valid-leaf copy and both pointer/counter advances. The
remaining source span is preserved using the derived whole-array
separation, never a supplied output row or trace. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafLoopStep
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TreeBoundaryData NLAFastL1TreeLeafMemory NLAFastL1TreeLeafLoopProgram
  NLAFastL1TreeLeafLoopData NLAFastL1TreeBoundaryCaller

def advanced (s : MachineState) : MachineState :=
  {bodyReturned s with
    pc:=9
    indices:=Function.update (bodyReturned s).indices 114488 (s.indices 114488+1)}

theorem leaf_step (r : Record) (rs : List Record) (source destination j : ℕ)
    (s : MachineState) (hp : s.pc=10) (h : Data (r::rs) source destination j s)
    (hSep : destination+9*(r::rs).length ≤ source ∨ source+3*(r::rs).length ≤ destination) :
    ∃ final,execute leafLoopProgram 13 s=some final ∧ final.pc=9 ∧
      Data rs (source+3) (destination+9) (j+1) final ∧
      final.memory=put s.memory destination 1 (key r) (label r) := by
  obtain ⟨c,hCall,hFetch,hMem,hBoundary,hOutside,hI,hR⟩:=leaf_in_caller loopPrefix tail
    (.indexAdd 114470 114470 114486 21) s (by simpa only [prefix_length] using hp)
    source destination r h.source h.destination (reads_head s.memory source r rs h.read_source)
  rw [←leaf_embed] at hCall hFetch
  have hCSource : c.indices 114470=source:=(hI 114470 (Or.inl (by decide))).trans h.source
  have hCDestination : c.indices 114471=destination:=(hI 114471 (Or.inl (by decide))).trans h.destination
  have hCCounter : c.indices 114488=j:=(hI 114488 (Or.inr (by decide))).trans h.counter
  have hCCount : c.indices 114480=s.indices 114480:=hI 114480 (Or.inr (by decide))
  have hOne : c.indices 114485=1:=(hI 114485 (Or.inr (by decide))).trans h.one
  have hThree : c.indices 114486=3:=(hI 114486 (Or.inr (by decide))).trans h.three
  have hNine : c.indices 114487=9:=(hI 114487 (Or.inr (by decide))).trans h.nine
  have hReturn:=body_return_execute c hFetch hThree hNine
  have hOneRet : (bodyReturned c).indices 114485=1:=by simpa [bodyReturned] using hOne
  have hBump : execute leafLoopProgram 1 (bodyReturned c)=some (advanced c):=by
    simpa [advanced,bodyReturned] using bump_execute (bodyReturned c) rfl hOneRet
  have hAll : execute leafLoopProgram 13 s=some (advanced c):=by
    rw [show (13:ℕ)=10+(2+1) by decide,execute_add,hCall,Option.bind_some,
      execute_add,hReturn,Option.bind_some]
    exact hBump
  have hMemory : (advanced c).memory=put s.memory destination 1 (key r) (label r):=hMem
  have hTail:=reads_tail s.memory source r rs h.read_source
  have hNewRead : ReadsRows (put s.memory destination 1 (key r) (label r)) (source+3) rs:=
    reads_put s.memory (source+3) destination rs 1 (key r) (label r) hTail (by
      simp only [List.length_cons] at hSep
      omega)
  have hNext : Data rs (source+3) (destination+9) (j+1) (advanced c):=by
    refine {count:=?_,counter:=?_,source:=?_,destination:=?_,one:=?_,three:=?_,nine:=?_,read_source:=?_}
    · have hc : (advanced c).indices 114480=c.indices 114480:=by simp [advanced,bodyReturned]
      rw [hc,hCCount,h.count]
      simp only [List.length_cons]
      omega
    · simp [advanced,bodyReturned,hCCounter]
    · simp [advanced,bodyReturned,hCSource]
    · simp [advanced,bodyReturned,hCDestination]
    · simpa [advanced,bodyReturned] using hOne
    · simpa [advanced,bodyReturned] using hThree
    · simpa [advanced,bodyReturned] using hNine
    · rw [hMemory]
      exact hNewRead
  exact ⟨advanced c,hAll,rfl,hNext,hMemory⟩

end NLAFastL1TreeLeafLoopStep
end
