module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontDataWork

@[expose] public section

/-! Both actual setup stages construct the zero-length all-point cache.
The dyadic ratio factor is guarded using the actual positive dimension. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontPrefix
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorFrontProgram
  NLAIndividualReferenceSelectorFrontHeader NLAIndividualReferenceSelectorFrontData

def prefixState (initial : MachineState) : MachineState :=
  callResult 2 (scalarFinished (headerState initial))

theorem prefix_cache (initial : MachineState) : Cache initial 0 (prefixState initial) := by
  have h:=header_result initial
  have hr : (headerState initial).registers=initial.registers :=
    NLANaturalIndexCode.run_reals headerAssignments {initial with pc:=0}
  have hm : (headerState initial).memory=initial.memory :=
    NLANaturalIndexCode.run_memory headerAssignments {initial with pc:=0}
  have hs:=scalar_values (headerState initial)
  rw [hr,h.count] at hs
  refine {
    zero:=h.zero
    one:=h.one
    two:=h.two
    count:=h.count
    nodes:=h.nodes
    alpha:=h.alpha
    beta:=h.beta
    gap:=h.gap
    score:=h.score
    source_frontier:=h.source_frontier
    output_end:=h.output_end
    gap_public:=h.gap_public
    score_public:=h.score_public
    weights_public:=h.weights_public
    counter:=h.counter
    bad_count:=h.bad_count
    maximum:=hs.1
    q_squared:=hs.2.1
    ratio_factor:=hs.2.2.1
    active_cutoff:=hs.2.2.2
    metadata:=?_
    reals:=?_
    memory:=?_
    gap_words:=?_
    score_words:=?_
  }
  · intro i hi
    exact header_index_frame initial i hi.2.2 hi.2.1
  · intro i hi
    exact (scalar_reals (headerState initial) i hi).trans (congrFun hr i)
  · intro a _
    exact congrFun hm a
  · intro i hi
    omega
  · intro i hi
    omega

theorem prefix_execute (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0) :
    execute frontProgram 28 initial=some (prefixState initial) := by
  let s1:=callResult 1 (headerState initial)
  have hNat:=NLANaturalIndexCode.program_correct headerAssignments {initial with pc:=0} rfl
  have heN : execute frontProgram 18 initial=some s1 :=
    execute_call 0 1 (NLANaturalIndexCode.program headerAssignments) (by decide) rfl initial _
      (by simpa only [address_zero] using hp) 17 hNat.1 hNat.2.1
  have hCount : 1 ≤ s1.indices 114100 := by
    change 1 ≤ (headerState initial).indices 114100
    rw [(header_result initial).count]
    omega
  have hScalar:=scalar_correct {s1 with pc:=0} rfl hCount
  have heS:=execute_call 1 2 scalarProgram (by decide) rfl s1 _ rfl 9 hScalar.1 hScalar.2
  rw [show (28:ℕ)=18+10 by decide,execute_add,heN,Option.bind_some]
  exact heS

theorem prefix_pc (initial : MachineState) : (prefixState initial).pc=address 2 := rfl

end NLAIndividualReferenceSelectorFrontPrefix
end
