module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGatherPolePanelWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSaveSpatialPoleControlsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorPolesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
theorem gather_live_pole_panel {n r l d F G:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(hd:d≤n)(view:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)
    (num:NumeratorInputs D G a)(room:G≤a.indices 31):
    ∃t f,execute (gatherPolePanel side) t a=some f ∧ Halted (gatherPolePanel side) f ∧
      t≤23+∑j∈Finset.range (n-d),rowPriceAt D side levels (d+j) ∧
      f.indices 181231=f.indices (savedPolePort side) ∧ f.indices (savedPolePort side)=a.indices 31+2*((n-d)*numeratorWidth side r l) ∧
      f.indices 31=a.indices 31+2*((n-d)*numeratorWidth side r l)+2*(n-d) ∧
      StoredPoleWords (sortedLowPole D levels side d) (f.indices (savedPolePort side)) (f.indices 31) f.memory ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      (∀ z,z<a.indices 31 → f.memory z=a.memory z) ∧
      (∀i∈spatialPersistentPorts,i≠savedPolePort side → f.indices i=a.indices i) ∧
      ∀i∈[187464,187465,187466],f.registers i=a.registers i:=by
  obtain ⟨u,g,ex,hg,price,_,rows,_,nodes,top,old,src,inputs⟩:=fetch_low_numerator_poles D levels side a pc dim cut hd view num room
  let g0:MachineState:={g with pc:=0}
  let f:=relocateState (fetchLowNumerator side).length (run (savePolePointer side) g0)
  obtain ⟨go,hf,pub,mem,re,idx⟩:=save_pole_pointer side g0 rfl
  have port(good:ℕ)(hi:good∈[31,181231,114003,114352,120002,120003,120004,181210,181211,181212,181213]):f.indices good=g.indices good:=by
    have ok:∀i∈[31,181231,114003,114352,120002,120003,120004,181210,181211,181212,181213],i≠savedPolePort side ∧ i≠192182:=by cases side <;>decide +kernel
    exact idx _ (ok _ hi).1 (ok _ hi).2
  have cap:f.indices 31=g.indices 31:=port _ (by decide)
  have saved:f.indices (savedPolePort side)=a.indices 31+2*((n-d)*numeratorWidth side r l):=pub.trans nodes
  obtain ⟨keep,real⟩:=gather_spatial_source_controls side ex
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ ex hg go,halted_sequence _ _ _ hf,?_,(port 181231 (by decide)).trans pub.symm,saved,cap.trans top,?_,?_,?_,?_,?_,?_⟩
  · change u+1+2≤_;omega
  · refine ⟨by rw [saved,cap,top],?_⟩
    intro i;rw [saved];exact (pair_preserved _ _ _ _ (congrFun mem _) (congrFun mem _)).trans (rows.nodes i.val i.isLt (lowSortedIndex d i) rfl)
  · exact src.transport (cap.symm ▸ src.live) (fun i _=>congrFun mem i) (fun i hi=>port i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;tauto))
  · exact inputs.transport (fun i _=>congrFun mem i) (fun i hi=>port i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢;tauto))
  · intro z lo;exact (congrFun mem z).trans (old z lo)
  · intro i hi except;have ok:∀i∈spatialPersistentPorts,i≠192182:=by decide +kernel
    exact (idx i except (ok _ hi)).trans (keep _ hi)
  · intro i hi;exact (congrFun re i).trans (real i hi)
end NLARootBatch.MomentConstruction
end
