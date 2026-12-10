module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsGeometryWork

@[expose] public section

/-! Short mathematical names for addresses actually computed by the header. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLAIndividualPhysicalSigns

def ytBase (initial : MachineState) : ℕ := initial.indices 31+arenaLength (initial.indices 0)
def vectorBase (initial : MachineState) (offset : ℕ) : ℕ :=
  ytBase initial+2*(initial.indices 0*initial.indices 0)+2*offset*initial.indices 0
def signBase (initial : MachineState) : ℕ :=
  initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)
def xtBase (initial : MachineState) : ℕ := initial.indices 31+virtualRight (initial.indices 0)

theorem Parameters.yt_base {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110025=ytBase initial := h.matrix_pointers.2.2.2

theorem Parameters.xt_base {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110027=xtBase initial := h.matrix_pointers.2.1

theorem Parameters.sign_bases {initial current : MachineState} (h : Parameters initial current) :
    current.indices 110030=signBase initial ∧ current.indices 110031=signBase initial+initial.indices 0 :=
  h.real_output_pointers

theorem Parameters.vector_base {initial current : MachineState} (h : Parameters initial current) (offset : Fin 6) :
    current.indices (110010+offset.val)=vectorBase initial offset.val := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=h.vector_pointers
  fin_cases offset
  · simpa only [vectorBase,ytBase,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using h0
  · simpa only [vectorBase,ytBase,Nat.mul_one] using h1
  · simpa only [vectorBase,ytBase,show (2:ℕ)*2=4 by decide] using h2
  · simpa only [vectorBase,ytBase,show (2:ℕ)*3=6 by decide] using h3
  · simpa only [vectorBase,ytBase,show (2:ℕ)*4=8 by decide] using h4
  · simpa only [vectorBase,ytBase,show (2:ℕ)*5=10 by decide] using h5

theorem vector_base_next (initial : MachineState) (offset : ℕ) :
    vectorBase initial offset+2*initial.indices 0=vectorBase initial (offset+1) := by
  unfold vectorBase
  ring

theorem yt_vector_start (initial : MachineState) :
    ytBase initial+2*(initial.indices 0*initial.indices 0)=vectorBase initial 0 := by
  simp only [vectorBase,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]

theorem signs_before_yt (initial : MachineState) :
    signBase initial+2*initial.indices 0 ≤ ytBase initial := by
  have hc:=(arena_layout (initial.indices 0)).1
  unfold signBase ytBase arenaLength virtualWeights virtualRight
  omega

theorem xt_before_yt (initial : MachineState) :
    xtBase initial+2*(initial.indices 0*initial.indices 0) ≤ ytBase initial := by
  unfold xtBase ytBase arenaLength virtualWeights
  simp only [pow_two]
  omega

end NLAIndividualAllocatedDirectionsState
end
