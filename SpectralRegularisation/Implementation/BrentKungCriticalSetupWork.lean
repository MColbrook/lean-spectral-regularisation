module

public import SpectralRegularisation.Implementation.BrentKungCriticalProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungCriticalSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungCriticalProgram

structure Inputs (NF NV fsrc vsrc B : ℕ) (s : MachineState) : Prop where
 fcount : s.indices 31000=NF
 vcount : s.indices 31001=NV
 fsource : s.indices 31002=fsrc
 vsource : s.indices 31003=vsrc
 arena : s.indices 31004=B

structure Cache (radix NF NV fsrc vsrc B : ℕ) (s : MachineState) : Prop where
 fcount : s.indices 31000=NF
 vcount : s.indices 31001=NV
 fsource : s.indices 31002=fsrc
 vsource : s.indices 31003=vsrc
 arena : s.indices 31004=B
 capacityValue : s.indices 31100=capacity NF NV
 vbase : s.indices 31101=vBase NF NV B
 dfbase : s.indices 31102=dFBase NF NV B
 dvbase : s.indices 31103=dVBase NF NV B
 paddedDF : s.indices 31104=paddedDFBase NF NV B
 paddedDV : s.indices 31105=paddedDVBase NF NV B
 output : s.indices 31106=outputBase NF NV B
 endpoint : s.indices 31107=workspaceEnd radix NF NV B

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b<19)
 (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
 (hpc : s.pc=address radix b) :
 execute (criticalProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
 obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
 exact execute_call radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared radix b next args s).memory=s.memory := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_memory]
theorem prepared_registers (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared radix b next args s).registers=s.registers := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_reals]
theorem prepared_index (radix b next r : ℕ) (args : List Assignment) (s : MachineState)
 (hOut : ∀ a∈args,r≠destination a) :
 (prepared radix b next args s).indices r=s.indices r := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 exact run_index_outside args {s with pc:=0} r hOut

theorem Cache.transfer (radix NF NV fsrc vsrc B : ℕ) {s t : MachineState}
 (h : Cache radix NF NV fsrc vsrc B s)
 (hf : ∀ r,31000≤r → r≤31107 → t.indices r=s.indices r) :
 Cache radix NF NV fsrc vsrc B t := by
 constructor
 · exact (hf _ (by decide) (by decide)).trans h.fcount
 · exact (hf _ (by decide) (by decide)).trans h.vcount
 · exact (hf _ (by decide) (by decide)).trans h.fsource
 · exact (hf _ (by decide) (by decide)).trans h.vsource
 · exact (hf _ (by decide) (by decide)).trans h.arena
 · exact (hf _ (by decide) (by decide)).trans h.capacityValue
 · exact (hf _ (by decide) (by decide)).trans h.vbase
 · exact (hf _ (by decide) (by decide)).trans h.dfbase
 · exact (hf _ (by decide) (by decide)).trans h.dvbase
 · exact (hf _ (by decide) (by decide)).trans h.paddedDF
 · exact (hf _ (by decide) (by decide)).trans h.paddedDV
 · exact (hf _ (by decide) (by decide)).trans h.output
 · exact (hf _ (by decide) (by decide)).trans h.endpoint

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem geometry_cache (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Inputs NF NV fsrc vsrc B s) :
 Cache radix NF NV fsrc vsrc B (prepared radix 0 1 (geometryAssignments radix) s) := by
 constructor
 all_goals simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
   geometryAssignments,run,applyAssignment,value,destination,h.fcount,h.vcount,h.fsource,h.vsource,h.arena,
   capacity,vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem geometry_pad_arguments (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Inputs NF NV fsrc vsrc B s) :
 (prepared radix 0 1 (geometryAssignments radix) s).indices 0=capacity NF NV ∧
 (prepared radix 0 1 (geometryAssignments radix) s).indices 1=NF ∧
 (prepared radix 0 1 (geometryAssignments radix) s).indices 16=fsrc ∧
 (prepared radix 0 1 (geometryAssignments radix) s).indices 17=B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
   geometryAssignments,run,applyAssignment,value,destination,h.fcount,h.vcount,h.fsource,h.vsource,h.arena,capacity]

theorem padVAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 2 3 padVAssignments s).indices 0=capacity NF NV ∧
 (prepared radix 2 3 padVAssignments s).indices 1=NV ∧
 (prepared radix 2 3 padVAssignments s).indices 16=vsrc ∧
 (prepared radix 2 3 padVAssignments s).indices 17=vBase NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,padVAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem derivativeFAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 4 5 derivativeFAssignments s).indices 0=capacity NF NV ∧
 (prepared radix 4 5 derivativeFAssignments s).indices 15=B ∧
 (prepared radix 4 5 derivativeFAssignments s).indices 16=dFBase NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,derivativeFAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem derivativeVAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 6 7 derivativeVAssignments s).indices 0=capacity NF NV ∧
 (prepared radix 6 7 derivativeVAssignments s).indices 15=vBase NF NV B ∧
 (prepared radix 6 7 derivativeVAssignments s).indices 16=dVBase NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,derivativeVAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem padDFAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 8 9 padDFAssignments s).indices 0=capacity NF NV ∧
 (prepared radix 8 9 padDFAssignments s).indices 1=capacity NF NV-1 ∧
 (prepared radix 8 9 padDFAssignments s).indices 16=dFBase NF NV B ∧
 (prepared radix 8 9 padDFAssignments s).indices 17=paddedDFBase NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,padDFAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem padDVAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 10 11 padDVAssignments s).indices 0=capacity NF NV ∧
 (prepared radix 10 11 padDVAssignments s).indices 1=capacity NF NV-1 ∧
 (prepared radix 10 11 padDVAssignments s).indices 16=dVBase NF NV B ∧
 (prepared radix 10 11 padDVAssignments s).indices 17=paddedDVBase NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,padDVAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem scaleAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 12 13 scaleAssignments s).indices 15=paddedDVBase NF NV B ∧
 (prepared radix 12 13 scaleAssignments s).indices 16=capacity NF NV := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,scaleAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem rowAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 15 16 rowAssignments s).indices 1100=capacity NF NV ∧
 (prepared radix 15 16 rowAssignments s).indices 1101=paddedDFBase NF NV B ∧
 (prepared radix 15 16 rowAssignments s).indices 1102=B ∧
 (prepared radix 15 16 rowAssignments s).indices 1103=vBase NF NV B ∧
 (prepared radix 15 16 rowAssignments s).indices 1104=paddedDVBase NF NV B ∧
 (prepared radix 15 16 rowAssignments s).indices 1105=outputBase NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,rowAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

theorem returnAssignments_values (radix NF NV fsrc vsrc B : ℕ) (s : MachineState)
 (h : Cache radix NF NV fsrc vsrc B s) :
 (prepared radix 17 18 returnAssignments s).indices 0=2*capacity NF NV-1 ∧
 (prepared radix 17 18 returnAssignments s).indices 16=outputBase NF NV B ∧
 (prepared radix 17 18 returnAssignments s).indices 17=workspaceEnd radix NF NV B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,returnAssignments,run,applyAssignment,value,destination,
  h.fcount,h.vcount,h.fsource,h.vsource,h.arena,h.capacityValue,h.vbase,h.dfbase,h.dvbase,
  h.paddedDF,h.paddedDV,h.output,h.endpoint,Nat.mul_comm]

end NLABrentKungCriticalSetup
