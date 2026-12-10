module

public import SpectralRegularisation.Implementation.StructuredGeneratorColumnRootWork
public import SpectralRegularisation.Implementation.StructuredInverseRawInputWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout

/-- Original dimensions and ordinary array addresses, with an explicitly
chosen fresh canonical base. Capacity computation is a separate charged stage. -/
structure Inputs (n N w a u v nodes base : ℕ) (s : MachineState) : Prop where
  old_order : s.indices 6700=n
  new_order : s.indices 6701=N
  width : s.indices 6702=w
  a_eq : s.indices 6703=a
  u_eq : s.indices 6704=u
  v_eq : s.indices 6705=v
  nodes_eq : s.indices 6706=nodes
  base_eq : s.indices 6707=base

def setupArguments : List Assignment := [
  .literal 6710 0,.literal 6711 2,
  .mul 6720 6701 6701,.mul 6721 6720 6711,.add 6708 6707 6721,
  .mul 6722 6701 6702,.mul 6723 6722 6711,.add 6709 6708 6723,
  .add 6712 6709 6723,.mul 6724 6700 6702,.mul 6725 6724 6711]

def aArguments : List Assignment := [
  .add 1100 6700 6710,.add 1101 6701 6710,.add 1102 6703 6710,.add 1103 6707 6710]

def uArguments : List Assignment := [
  .add 6400 6725 6710,.add 6401 6723 6710,.add 6402 6704 6710,.add 6403 6708 6710]

def vArguments : List Assignment := [
  .add 6500 6700 6710,.add 6501 6701 6710,.add 6502 6702 6710,
  .add 6503 6705 6710,.add 6504 6709 6710]

def nodeArguments : List Assignment := [
  .add 6200 6700 6710,.add 6201 6701 6710,.add 6202 6706 6710,.add 6203 6712 6710]

def sources : List Program := [program setupArguments,program aArguments,
  NLAIdentityPaddingProgram.paddingProgram,program uArguments,NLAStructuredWordPaddingProgram.padProgram,
  program vArguments,NLAStructuredGeneratorColumnProgram.columnProgram,
  program nodeArguments,NLAStructuredNodeExtensionProgram.extensionProgram]

def paddingProgram : Program := chainCode sources 0 (programSize sources)++[.halt]

def finish (n N w v base : ℕ) : ℕ :=
  base+4*N*N+NLAStructuredGeneratorColumnProgram.finish n N w v (inputV N w base)+inputEnd N w base

def clock (n N w : ℕ) : ℕ := 100*(N*N+1)+(12*N*w+22)+
  NLAStructuredGeneratorColumnProgram.clock n N w+(12*n+9*(N-n)+26)+37

structure Caches (n N w a u v nodes base : ℕ) (s : MachineState) : Prop extends Inputs n N w a u v nodes base s where
  u_output : s.indices 6708=inputU N w base
  v_output : s.indices 6709=inputV N w base
  node_output : s.indices 6712=inputNodes N w base
  old_words : s.indices 6725=2*n*w
  new_words : s.indices 6723=2*N*w
  zero : s.indices 6710=0

theorem setup_safe : NLANaturalIndexSSA.Safe setupArguments := by decide

theorem setup_input_frame (s : MachineState) (i : ℕ) (hlo : 6700 ≤ i) (hhi : i ≤ 6707) :
    (run setupArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [setupArguments,destination]
  omega

theorem setup_high_frame (s : MachineState) (i : ℕ) (hi : 6800 ≤ i) :
    (run setupArguments {s with pc:=0}).indices i=s.indices i := by
  apply run_index_outside
  simp [setupArguments,destination]
  omega

theorem setup_values (n N w a u v nodes base : ℕ) (s : MachineState)
    (h : Inputs n N w a u v nodes base s) :
    Caches n N w a u v nodes base (run setupArguments {s with pc:=0}) := by
  let t := run setupArguments {s with pc:=0}
  have hEq (a : Assignment) (ha : a∈setupArguments) : t.indices (destination a)=value a t.indices :=
    NLANaturalIndexSSA.run_equations setupArguments setup_safe {s with pc:=0} a ha
  have h0 : t.indices 6710=0 := hEq (.literal 6710 0) (by simp [setupArguments])
  have h1 : t.indices 6711=2 := hEq (.literal 6711 2) (by simp [setupArguments])
  have h2 : t.indices 6720=t.indices 6701*t.indices 6701 := hEq (.mul 6720 6701 6701) (by simp [setupArguments])
  have h3 : t.indices 6721=t.indices 6720*t.indices 6711 := hEq (.mul 6721 6720 6711) (by simp [setupArguments])
  have h4 : t.indices 6708=t.indices 6707+t.indices 6721 := hEq (.add 6708 6707 6721) (by simp [setupArguments])
  have h5 : t.indices 6722=t.indices 6701*t.indices 6702 := hEq (.mul 6722 6701 6702) (by simp [setupArguments])
  have h6 : t.indices 6723=t.indices 6722*t.indices 6711 := hEq (.mul 6723 6722 6711) (by simp [setupArguments])
  have h7 : t.indices 6709=t.indices 6708+t.indices 6723 := hEq (.add 6709 6708 6723) (by simp [setupArguments])
  have h8 : t.indices 6712=t.indices 6709+t.indices 6723 := hEq (.add 6712 6709 6723) (by simp [setupArguments])
  have h9 : t.indices 6724=t.indices 6700*t.indices 6702 := hEq (.mul 6724 6700 6702) (by simp [setupArguments])
  have h10 : t.indices 6725=t.indices 6724*t.indices 6711 := hEq (.mul 6725 6724 6711) (by simp [setupArguments])
  have hInputs : Inputs n N w a u v nodes base t :=
    ⟨(setup_input_frame s 6700 (by decide) (by decide)).trans h.old_order,
      (setup_input_frame s 6701 (by decide) (by decide)).trans h.new_order,
      (setup_input_frame s 6702 (by decide) (by decide)).trans h.width,
      (setup_input_frame s 6703 (by decide) (by decide)).trans h.a_eq,
      (setup_input_frame s 6704 (by decide) (by decide)).trans h.u_eq,
      (setup_input_frame s 6705 (by decide) (by decide)).trans h.v_eq,
      (setup_input_frame s 6706 (by decide) (by decide)).trans h.nodes_eq,
      (setup_input_frame s 6707 (by decide) (by decide)).trans h.base_eq⟩
  change Caches n N w a u v nodes base t
  refine ⟨hInputs,?_,?_,?_,?_,?_,h0⟩
  all_goals try dsimp only [inputU,inputV,inputNodes]
  all_goals simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,
    hInputs.old_order,hInputs.new_order,hInputs.width,hInputs.base_eq]
  all_goals ring

end NLAStructuredInversePaddingProgram
