module

public import SpectralRegularisation.Implementation.RootAssemblyMomentIntegerPlanesFreshWork
public import SpectralRegularisation.Implementation.RootBatchPreparedResidentRWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed NLARootBatch.TriangularPreparation

def spatialResidentPorts:List Assignment:=[.literal 185225 0,.add 132810 185202 185225,.add 132701 185203 185225,
 .add 132702 187463 185225,.add 132811 132870 185225,.add 132812 132871 185225,
 .add 132813 132872 185225,.add 132814 132873 185225]
def spatialScalarPublication:=sequenceProgram (program spatialResidentPorts) installTriangleScalars
def buildSpatialResident:=sequenceProgram integerPlanesProgram spatialScalarPublication

theorem publish_spatial_scalar_ports (a:MachineState)(pc:a.pc=0)(b rows cols:ℕ)
    (bits:a.indices 187463=b)(height:a.indices 185202=rows)(width:a.indices 185203=cols):
    ∃f,execute spatialScalarPublication (9*b+3*rows+57) a=some f ∧ Halted spatialScalarPublication f ∧
       f.indices 132702=26*b ∧ f.indices 132810=rows ∧ f.indices 132701=cols ∧ f.registers 132730=groupMesh b ∧
       f.registers 132731=(groupMantissa b:ℝ) ∧ f.registers 132732=((2^(26*b):ℕ):ℝ) ∧ f.registers 132817=((2^(26*b):ℕ):ℝ)^rows ∧
       (∀p,f.indices (nextColumn p)=a.indices (planeColumn p) ∧ f.indices (nextBias p)=a.indices (planeBias p)) ∧
       f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧
       (∀i,186000≤ i → f.indices i=a.indices i ∧ f.registers i=a.registers i):=by
  obtain ⟨go,hh,_⟩:=program_correct spatialResidentPorts a pc
  let c:MachineState:={run spatialResidentPorts a with pc:=0}
  have fact:c.indices 132702=b ∧ c.indices 132810=rows ∧ c.indices 132701=cols ∧
      (∀p,c.indices (nextColumn p)=a.indices (planeColumn p) ∧ c.indices (nextBias p)=a.indices (planeBias p)) ∧
      c.indices 31=a.indices 31:=by
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals try (solve | simp [c,spatialResidentPorts,run,applyAssignment,destination,value,bits,height,width])
    intro p;cases p <;>simp [c,spatialResidentPorts,run,applyAssignment,destination,value,planeColumn,planeBias,nextColumn,nextBias]
  obtain ⟨f,ex,stop,encoded,mesh,shift,radix,place,mem,ix,_,high,hr⟩:=install_triangle_scalars c rfl b rows fact.1 fact.2.1
  have keep(i:ℕ)(hi:186000≤ i):c.indices i=a.indices i:=by
    change (run spatialResidentPorts a).indices i=a.indices i
    apply run_index_outside;intro z hz eq
    have outside:i∉spatialResidentPorts.map destination:=by simp [spatialResidentPorts,destination];omega
    exact outside (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  have sum:9*b+3*rows+57=8+1+(9*b+3*rows+48):=by omega
  refine ⟨_,sum ▸ execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ stop,encoded,
    (ix _ (by decide) (by decide)).trans fact.2.1,(ix _ (by decide) (by decide)).trans fact.2.2.1,
    mesh,shift,radix,place,?_,(ix 31 (by decide) (by decide)).trans fact.2.2.2.2,mem.trans (run_memory _ _),?_⟩
  · intro p;exact ⟨(ix _ (by cases p <;>decide) (by cases p <;>decide)).trans (fact.2.2.2.1 p).1,
      (ix _ (by cases p <;>decide) (by cases p <;>decide)).trans (fact.2.2.2.1 p).2⟩
  · intro i hi;exact ⟨(high i (by omega)).trans (keep i hi),(hr i (by omega)).trans (congrFun (run_reals spatialResidentPorts a) i)⟩

theorem mesh_integer_identity (v:ℤ)(b:ℕ):meshInt ((v:ℝ)*groupMesh b) (groupMesh b)=v:=by
  have pos:0<groupMesh b:=by unfold groupMesh groupScale;positivity
  simp [meshInt,pos.ne']
end NLARootBatch.MomentConstruction
end
