module

public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredTriangularBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLANaturalIndexCode NLARootBatch.Packed NLANodewiseQuotient

/-- Publish the actual product pointer and reserve its complex output words.
The packed block's frontier otherwise points to the beginning of its output. -/
def finishMomentProduct : List Assignment := [
  .literal 184100 2, .literal 184103 0, .add 184102 31 184103,
  .mul 184101 132701 184100, .add 31 31 184101]

def residentMomentProduct := sequenceProgram installR
  (sequenceProgram packedBlockProgram (program finishMomentProduct))

/-- A real execution of a previously packed complex block on one ordinary
input vector. The output is made live before another Gram-column call. -/
theorem resident_moment_product {N b rows w : ℕ}
    {mat : Bool → ℕ → ℕ → ℝ} (a : MachineState) (pc : a.pc=0)
    (resident : ResidentR a N b rows w mat)
    (span : a.indices 132790+2*w≤a.indices 31)
    (amp : ∀ j<w, ‖complexWord a.memory (a.indices 132790+2*j)‖≤16*(N:ℝ)*groupScale b) :
    ∃ t f, execute residentMomentProduct t a=some f ∧ Halted residentMomentProduct f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+30*rows+25 ∧
      f.indices 184102=a.indices 31+4*(w+rows) ∧
      f.indices 31=a.indices 31+4*(w+rows)+2*rows ∧
      (∀ i<rows, ‖complexWord f.memory (f.indices 184102+2*i)-
        4*trueComplexProduct (installedR a) w mat i‖≤16*rowTolerance N b) ∧
      (∀ x, x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨install,installHalt⟩ := install_r_execute a pc
  let c := {installedR a with pc:=0}
  have scene : ComplexGroup c N b rows w mat := by
    exact scene_at (install_r_scene a resident span amp)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, le_rfl⟩
  obtain ⟨portsWidth,portsRows,_,_,_,start,one,front,memory,gain⟩ := installed_r_values a
  obtain ⟨u,g,product,productHalt,cost,top,values,old⟩ := packed_block c rfl scene start one
  have gRows : g.indices 132701=rows := by
    exact (execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex; decide +kernel) product).trans scene.parameters.height
  let d := {g with pc:=0}
  obtain ⟨finish,finishHalt,_⟩ := program_correct finishMomentProduct d rfl
  let f := relocateState installR.length
    (relocateState packedBlockProgram.length (run finishMomentProduct d))
  have ptr : f.indices 184102=g.indices 31 := by
    simp [f,d,relocateState,finishMomentProduct,run,applyAssignment,destination,value]
  have endpoint : f.indices 31=g.indices 31+2*rows := by
    simp [f,d,relocateState,finishMomentProduct,run,applyAssignment,destination,value,gRows,Nat.mul_comm]
  have mem : f.memory=g.memory := rfl
  have top' : g.indices 31=a.indices 31+4*(w+rows) := top.trans (congrArg (fun v=>v+4*(w+rows)) front)
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ install installHalt
    (execute_sequence _ _ _ _ _ _ _ product productHalt finish),
    halted_sequence _ _ _ (halted_sequence _ _ _ finishHalt),?_,ptr.trans top',?_,?_,?_⟩
  · change 16+1+(u+1+5)≤_
    omega
  · rw [endpoint,top']
  · intro i hi
    obtain ⟨v,word,error⟩ := values i hi
    rw [mem,ptr,word]
    change ‖(c.registers 132799:ℂ)*v-4*trueComplexProduct c w mat i‖≤_
    change (installedR a).registers 132799=4 at gain
    have cg : c.registers 132799=4 := gain
    rw [cg]
    push_cast
    rw [←mul_sub,norm_mul]
    norm_num
    linarith
  · intro x hx
    rw [mem]
    exact (old x (front.symm ▸ hx)).trans (congrFun memory x)

end NLARootBatch.MomentConstruction
end
