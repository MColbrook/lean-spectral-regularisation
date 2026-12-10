module

public import SpectralRegularisation.Implementation.StructuredInverseDFSProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSCallArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSProgram

theorem copy_register_value (args : List Assignment) (hSafe : Safe args) (s : MachineState)
    (target source : ℕ) (hMember : Assignment.add target source 6010 ∈ args) (hSource : 6000 ≤ source)
    (hBound : ∀ a ∈ args, destination a < 6000) (hZero : s.indices 6010=0) :
    (run args {s with pc:=0}).indices target=s.indices source := by
  have hi (i : ℕ) (hlo : 6000 ≤ i) : (run args {s with pc:=0}).indices i=s.indices i := by
    apply run_index_outside
    intro a ha
    have hA := hBound a ha
    omega
  have he := run_equations args hSafe {s with pc:=0} (.add target source 6010) hMember
  change (run args {s with pc:=0}).indices target=
    (run args {s with pc:=0}).indices source+(run args {s with pc:=0}).indices 6010 at he
  simpa only [hi source hSource,hi 6010 (by decide),hZero,Nat.add_zero] using he

theorem arguments_high_frame (args : List Assignment) (s : MachineState)
    (hBound : ∀ a ∈ args, destination a < 6000) :
    ∀ i, 6000 ≤ i → (run args {s with pc:=0}).indices i=s.indices i := by
  intro i hlo
  apply run_index_outside
  intro a ha
  have hA := hBound a ha
  omega

theorem schur_arguments_inputs (N n w base : ℕ) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    NLAStructuredInverseSchurProgram.Inputs (firstData N n w base) (run schurArguments {s with pc:=0}) := by
  have hSafe : Safe schurArguments := by decide
  have hBound : ∀ a ∈ schurArguments, destination a < 6000 := by simp [schurArguments,destination]
  constructor
  · apply (copy_register_value schurArguments hSafe s 4200 6002 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCore.half
  · apply (copy_register_value schurArguments hSafe s 4201 6004 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCore.width
  · apply (copy_register_value schurArguments hSafe s 4202 6030 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6030,principal N n w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4203 6031 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6031,upper N n w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4204 6032 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6032,lower N n w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4205 6033 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6033,lowerRight N n w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4206 6026 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6026,inputU N w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4207 6047 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6047,inputU N w base+2*n*w) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4208 6034 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6034,leftV N n w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4209 6035 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6035,rightV N n w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4210 6028 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6028,inputNodes N w base) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4211 6048 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6048,inputNodes N w base+2*n) (by simp [cachePairs])
  · apply (copy_register_value schurArguments hSafe s 4212 6036 (by simp [schurArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6036,firstBase N n w base) (by simp [cachePairs])

theorem after_arguments_inputs (N n w base : ℕ) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    NLAStructuredInverseAfterChildProgram.Inputs (afterData N n w base) (run afterArguments {s with pc:=0}) := by
  have hSafe : Safe afterArguments := by decide
  have hBound : ∀ a ∈ afterArguments, destination a < 6000 := by simp [afterArguments,destination]
  constructor
  · apply (copy_register_value afterArguments hSafe s 4600 6002 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCore.half
  · apply (copy_register_value afterArguments hSafe s 4601 6004 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCore.width
  · apply (copy_register_value afterArguments hSafe s 4602 6030 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6030,principal N n w base) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4603 6045 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6045,secondInverse N n w base) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4604 6041 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6041,NLAStructuredInverseSchurProgram.upperSolve (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4605 6042 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6042,NLAStructuredInverseSchurProgram.lowerSolve (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4606 6037 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6037,NLAStructuredInverseSchurProgram.leftFactor (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4607 6038 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6038,NLAStructuredInverseSchurProgram.rightFactor (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4608 6039 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6039,NLAStructuredInverseSchurProgram.schurU (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4609 6040 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6040,NLAStructuredInverseSchurProgram.schurV (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4610 6044 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6044,NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4611 6028 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6028,inputNodes N w base) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4612 6048 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6048,inputNodes N w base+2*n) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4613 6046 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCache (6046,NLAStructuredInverseDFSLayout.childBase N n w base) (by simp [cachePairs])
  · apply (copy_register_value afterArguments hSafe s 4614 6003 (by simp [afterArguments]) (by decide) hBound hCore.zero).trans
    exact hCore.base_eq

end NLAStructuredInverseDFSCallArguments
