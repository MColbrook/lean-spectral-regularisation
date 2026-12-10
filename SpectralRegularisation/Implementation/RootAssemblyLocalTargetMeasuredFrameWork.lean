module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPublicationPortsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCompleteAtlasFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
def measuredSourceKeys:List ℕ:=[113707,140017,180000,185150,185151,186203,187430,187431,187432,187433,187434,
  187440,187441,187442,187443,187444,187460,187461,187462,187463,187480,187481,
  193270,193271,193272,193273,193274,193275,193276,193277]
def savedHierarchyKeys:List ℕ:=[190379,194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017]
structure MeasurementFrame (a f:MachineState):Prop where
  growth:a.indices 31≤f.indices 31
  memory:∀y,y<a.indices 31 → f.memory y=a.memory y
  source:∀i,i∈measuredSourceKeys → f.indices i=a.indices i
  saved:∀i,i∈savedHierarchyKeys → f.indices i=a.indices i
  realWord:∀i,i∈[106180,187464,187465,187466] → f.registers i=a.registers i
theorem frame_of_measured_side {a f:MachineState}(side:Bool)(grow:a.indices 31≤f.indices 31)
    (mem:∀y,y<a.indices 31 → f.memory y=a.memory y)
    (pointers:∀i,i∈activeSourcePorts → i∈publicationTargetPorts side → f.indices i=a.indices i)
    (held:∀i,i∈querySweepCarry → i∈publicationTargetPorts side → f.indices i=a.indices i)
    (rad:f.registers 106180=a.registers 106180)(mesh:∀i,i∈[187464,187465,187466] → f.registers i=a.registers i):
    MeasurementFrame a f:=by
  have sources:∀i∈measuredSourceKeys,i∈activeSourcePorts ∧ i∈publicationTargetPorts side:=by cases side <;>decide +kernel
  have save:∀i∈savedHierarchyKeys,i∈querySweepCarry ∧ i∈publicationTargetPorts side:=by cases side <;>decide +kernel
  refine ⟨grow,mem,fun i h=>pointers i (sources i h).1 (sources i h).2,fun i h=>held i (save i h).1 (save i h).2,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with eq|other
  · subst i;exact rad
  · exact mesh i other
theorem MeasurementFrame.trans {a b f:MachineState}(v:MeasurementFrame a b)(w:MeasurementFrame b f):MeasurementFrame a f:=
  ⟨v.growth.trans w.growth,fun y h=>(w.memory y (h.trans_le v.growth)).trans (v.memory y h),
   fun i k=>(w.source i k).trans (v.source i k),fun i k=>(w.saved i k).trans (v.saved i k),
   fun i k=>(w.realWord i k).trans (v.realWord i k)⟩
end NLARootBatch.LocalTarget
end
