module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLABrentKungInverseRepresentativeProgram

def reductionArena (e B : ℕ) : ℕ := B+2*e
def gcdArena (power NV e B : ℕ) : ℕ :=
  reductionArena e B+(134*(2^power)+24)*(NV+(e+1))

structure Inputs (NP NV e a b m B : ℕ) (s : MachineState) : Prop where
  numerator_count : s.indices 26000=NP
  denominator_count : s.indices 26001=NV
  degree : s.indices 26002=e
  numerator : s.indices 26003=a
  denominator : s.indices 26004=b
  modulus : s.indices 26005=m
  arena : s.indices 26006=B

structure Cache (power NP NV e a b m B : ℕ) (s : MachineState) : Prop
    extends Inputs NP NV e a b m B s where
  one : s.indices 26100=1
  two : s.indices 26101=2
  modulus_count : s.indices 26102=e+1
  node_arena : s.indices 26103=reductionArena e B
  gcd_arena : s.indices 26104=gcdArena power NV e B
  multiplier : s.indices 26105=134*(2^power)+24

theorem reduction_values (power NP NV e a b m B : ℕ) (s : MachineState)
    (h : Inputs NP NV e a b m B s) :
    Cache power NP NV e a b m B (run (reductionAssignments power) s) ∧
      (run (reductionAssignments power) s).indices 2300=NV ∧
      (run (reductionAssignments power) s).indices 2301=e+1 ∧
      (run (reductionAssignments power) s).indices 2302=b ∧
      (run (reductionAssignments power) s).indices 2303=m ∧
      (run (reductionAssignments power) s).indices 2304=reductionArena e B ∧
      (run (reductionAssignments power) s).indices 2305=e ∧
      (run (reductionAssignments power) s).indices 2306=B := by
  rcases h with ⟨hn,hv,he,ha,hb,hm,hB⟩
  constructor
  · refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [reductionAssignments,run,applyAssignment,value,destination,reductionArena,gcdArena,
        hn,hv,he,ha,hb,hm,hB,Nat.mul_comm]
  · simp [reductionAssignments,run,applyAssignment,value,destination,reductionArena,
      hn,hv,he,ha,hb,hm,hB,Nat.mul_comm]

theorem gcd_values (power NP NV e a b m B : ℕ) (s : MachineState)
    (h : Cache power NP NV e a b m B s) :
    (run gcdAssignments s).indices 2000=e+1 ∧
      (run gcdAssignments s).indices 2001=e ∧
      (run gcdAssignments s).indices 2002=m ∧
      (run gcdAssignments s).indices 2003=B ∧
      (run gcdAssignments s).indices 2004=gcdArena power NV e B := by
  simp [gcdAssignments,run,applyAssignment,value,destination,
    h.modulus_count,h.degree,h.modulus,h.arena,h.gcd_arena]

theorem representative_values (NP NV e a b m B cap inverse front : ℕ) (s : MachineState)
    (h : Inputs NP NV e a b m B s) (hc : s.indices 17=cap)
    (hi : s.indices 19=inverse) (hf : s.indices 18=front) :
    (run representativeAssignments s).indices 25000=NP ∧
      (run representativeAssignments s).indices 25001=cap ∧
      (run representativeAssignments s).indices 25002=e ∧
      (run representativeAssignments s).indices 25003=a ∧
      (run representativeAssignments s).indices 25004=inverse ∧
      (run representativeAssignments s).indices 25005=m ∧
      (run representativeAssignments s).indices 25006=front := by
  simp [representativeAssignments,run,applyAssignment,value,destination,
    h.numerator_count,h.degree,h.numerator,h.modulus,hc,hi,hf]

theorem argument_frame (s : MachineState) (args : List Assignment)
    (h : args∈[gcdAssignments,representativeAssignments]) (i : ℕ) (hi : 26000 ≤ i) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [gcdAssignments,representativeAssignments,destination] <;> omega

theorem node_workspace_before (power NV e B : ℕ) :
    NLAPolynomialRemainderNodeCalls.workspaceEnd (2^power) NV (reductionArena e B) e ≤
      gcdArena power NV e B := by
  exact NLAPolynomialRemainderNodeBounds.workspaceEnd_le (2^power) NV (reductionArena e B)
    e (e+1) (NV+(e+1)) (by omega) (by omega) le_rfl

theorem ordered_buffers (power NV e B : ℕ) :
    B+2*e=reductionArena e B ∧ reductionArena e B≤gcdArena power NV e B := by
  dsimp [reductionArena,gcdArena]
  omega

end NLABrentKungInverseRepresentativeSetup
end
