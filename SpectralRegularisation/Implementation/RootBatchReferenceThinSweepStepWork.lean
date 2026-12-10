module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepAdvanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 2500000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.GroupDriver NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLAIndividualReferenceSelector

def thinGroupPrice {n r l : ℕ} (D : SourceData n r l) (left : Bool) (levels : Fin n→ℕ)
    (g : Fin (groupCount (orderedLevel levels))) :=
  let lev:=orderedLevel levels
  let sz:=groupSize lev g
  let w:=numeratorWidth left r l
  let b:=2^groupLevel lev g
  (15+directoryReadPrice lev g+∑ j∈Finset.range sz,rowPriceAt D left levels (runStart lev g+j))+1+
    (9*b+56+2200*(sz+1)*(w+1)^2+2*(sz*w*(7*(26*b)+26)+4*sz+w*(15*sz+12)+34)+2)+1+
    (directoryReadPrice lev g+6*b+3*sz+103)

def thinPriceAt {n r l : ℕ} (D : SourceData n r l) (left : Bool) (levels : Fin n→ℕ) (j : ℕ) :=
  if h:j<groupCount (orderedLevel levels) then thinGroupPrice D left levels ⟨j,h⟩ else 0

theorem actual_thin_group_step {p : Parameters} {r l F G original active floor : ℕ} (D : SourceData p.n r l)
    (ready : MachineState) (left : Bool) (anchor : ℕ→ℝ) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    F≤active → G≤active → original+5*groupCount lev≤active → active+21*groupCount lev≤floor →
    StepContract (constructThinGroup left) (groupCount lev)
      (fun j=>ThinSweepState left D levels F G original active floor j anchor) (thinPriceAt D left levels) := by
  intro levels lev FV GV dir arena j hj s atj state
  let g : Fin (groupCount lev):=⟨j,hj⟩
  let size:=groupSize lev g
  let b:=2^groupLevel lev g
  let w:=numeratorWidth left r l
  have ptr : descriptorPointer left s=active+21*j:=by unfold descriptorPointer;rw [state.side,atj.number]
  have hi:=state.live
  have row : StoredRun lev (s.indices 180013) g s.memory:=state.table ▸ state.directory g
  obtain ⟨u,v,t,src,packed,out,q,U,_,_,ex,hx,fac,record,frame,cp,cf,cw⟩:=
    construct_thin_group D ready left g s atj.pc state.dim atj.number row (by change s.indices 180013+5*j+5≤s.indices 31;rw [state.table];omega)
      (by rw [ptr];omega) state.view state.numerators (GV.trans (by omega))
  have port:=construct_thin_permanent_ports left ex
  have grow : s.indices 31≤out.indices 31:=(Nat.le_add_right ..).trans fac.exceptional_span
  rw [ptr] at record frame
  have archive:=archive_thin hi fac record
  have inv:=advance_thin_invariant g rfl state FV GV dir arena grow port.1 port.2.2 archive frame
  have bumped:=inv.after_pc_counter (f:=NLARootBatch.GroupDriver.afterGroup out) rfl (fun k h _=>after_group_index_frame out k h)
  refine ⟨_,out,ex,hx,(port.1 _ (by decide)).trans atj.number,(port.1 _ (by decide)).trans atj.count,
    port.2.1.trans atj.one,bumped,?_⟩
  have rank : q≤w:=fac.small.trans (min_le_right ..)
  have packCap : v≤9*b+56+2200*(size+1)*(w+1)^2+2*(size*w*(7*(26*b)+26)+4*size+w*(15*size+12)+34)+2 := by
    apply cf.trans;gcongr
  change u≤15+directoryReadPrice lev g+∑ i∈Finset.range size,rowPriceAt D left levels (runStart lev g+i) at cp
  change t≤directoryReadPrice lev g+6*b+3*size+103 at cw
  rw [thinPriceAt,dif_pos hj]
  change u+1+v+1+t≤(15+directoryReadPrice lev g+∑ i∈Finset.range size,rowPriceAt D left levels (runStart lev g+i))+1+
      (9*b+56+2200*(size+1)*(w+1)^2+2*(size*w*(7*(26*b)+26)+4*size+w*(15*size+12)+34)+2)+1+
      (directoryReadPrice lev g+6*b+3*size+103)
  omega
end NLARootBatch.ReferenceTransport
end
