module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSaveSpatialPoleControlsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorPolesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped BigOperators
def sortedLowPole {n r l:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(d:ℕ)(i:Fin (n-d)):ℂ:=
  sourcePole side D (sortedPermutation levels (lowSortedIndex d i))

structure StoredPoleWords {k:ℕ}(x:Fin k→ℂ)(ptr top:ℕ)(m:ℕ→ℝ):Prop where
  live:ptr+2*k≤top
  read:∀ i,NLAPolynomialDegree.readComplex m ptr i.val=x i

theorem StoredPoleWords.copy {k ptr top top':ℕ}{x:Fin k→ℂ}{m m':ℕ→ℝ}(p:StoredPoleWords x ptr top m)
    (grow:top≤top')(same:∀ i,ptr ≤ i → i<ptr+2*k → m' i=m i):StoredPoleWords x ptr top' m':=by
  refine ⟨p.live.trans grow,?_⟩
  intro i;apply Eq.trans _ (p.read i);apply pair_preserved
  · exact same _ (Nat.le_add_right _ _) (by have:=i.isLt;omega)
  · exact same _ (by omega) (by have:=i.isLt;omega)

def gatherPolePanel (side:Bool):=sequenceProgram (fetchLowNumerator side) (program (savePolePointer side))
theorem gather_pole_panel {n r l d F G:ℕ}(D:SourceData n r l)(levels:Fin n→ℕ)(side:Bool)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(hd:d≤n)(view:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)
    (num:NumeratorInputs D G a)(room:G≤a.indices 31):
    ∃t f,execute (gatherPolePanel side) t a=some f ∧ Halted (gatherPolePanel side) f ∧
      t≤23+∑j∈Finset.range (n-d),rowPriceAt D side levels (d+j) ∧
      f.indices (savedPolePort side)=a.indices 31+2*((n-d)*numeratorWidth side r l) ∧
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
  have port(good:ℕ)(hi:good∈[31,114003,114352,120002,120003,120004,181210,181211,181212,181213]):f.indices good=g.indices good:=by
    have ok:∀i∈[31,114003,114352,120002,120003,120004,181210,181211,181212,181213],i≠savedPolePort side ∧ i≠192182:=by cases side <;>decide +kernel
    exact idx _ (ok _ hi).1 (ok _ hi).2
  have cap:f.indices 31=g.indices 31:=port _ (by decide)
  have saved:f.indices (savedPolePort side)=a.indices 31+2*((n-d)*numeratorWidth side r l):=pub.trans nodes
  obtain ⟨keep,real⟩:=gather_spatial_source_controls side ex
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ ex hg go,halted_sequence _ _ _ hf,?_,saved,cap.trans top,?_,?_,?_,?_,?_,?_⟩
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
