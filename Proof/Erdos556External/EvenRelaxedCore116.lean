module
public meta import Lean.PrivateName
import all Erdos556External.ExactEvenSmallOrders
import all Erdos556External.InitialHereditaryCore
import all Erdos556External.ActualCoreComponents
import Lean

/-! Private necessary upstream recruitment for the r85 even116 chain.
Christian Hissibini. The relaxed ramp is a proof variant recorded before
this source. It recruits the minimum actual induced colour graph from the
real complete-graph colouring. Triangle/connectivity and smaller cuts remain
open consumers; no such mathematical witness is supplied here.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.EvenRelaxedCore116
open RamseyC9 Erdos556 ExteriorBlockReduction ExteriorPotential
open scoped Classical
set_option autoImplicit false

macro "evenRampFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialHereditaryCore name.getId))

def offset (k : Nat) : Nat := (k-2)/6
def base (k : Nat) : Nat := 4*k-3
def quarter (s : Nat) : Nat :=
 (evenRampFact% Erdos556External.InitialHereditaryCore.quarterSum) s
def ceiling (k s : Nat) : Nat :=
 if s≤base k then WoodallEven.cap (2*k-2) (s-1)
 else quarter (s-2)+offset k*(s-base k)+quarter (base k-2)

private theorem quarter_base (k : Nat) (three : 3≤k) :
    quarter (base k-2)=(k-1)*(2*k-1) := by
  have div : (base k-2)/4=k-2 := by unfold base;omega
  have rem : (base k-2)%4=3 := by unfold base;omega
  change ((base k-2)/4+1)*(2*((base k-2)/4)+(base k-2)%4)=_
  rw [div,rem]
  congr 1 <;> omega

private theorem cap_base (k : Nat) (three : 3≤k) :
    WoodallEven.cap (2*k-2) (base k-1)=2*quarter (base k-2) := by
  have first : ¬base k-1≤2*k-2 := by unfold base;omega
  have second : base k-1≤2*(2*k-2) := by unfold base;omega
  have remainder : base k-1-(2*k-2)=2*k-2 := by unfold base;omega
  have successor : 2*k-2+1=2*k-1 := by omega
  rw [WoodallEven.cap,if_neg first,if_pos second,remainder]
  simp only [triangle,successor]
  rw [←two_mul,InitialHereditaryCore.choose_twice,quarter_base k three]
  have double : 2*k-1-1=2*(k-1) := by omega
  rw [double]
  ring

theorem ceiling_above (k s : Nat) (three : 3≤k) (above : base k≤s) :
    ceiling k s=quarter (s-2)+offset k*(s-base k)+quarter (base k-2) := by
  by_cases same : s=base k
  · subst s
    rw [ceiling,if_pos (Nat.le_refl _),cap_base k three]
    simp only [Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    ring
  · exact if_neg (by omega)

theorem ceiling_step (k p : Nat) (three : 3≤k) (above : base k≤p) :
    ceiling k (p+1)=ceiling k p+(p+2)/4+offset k := by
  have positive : 2≤p := by unfold base at above;omega
  have step := (evenRampFact% Erdos556External.InitialHereditaryCore.quarter_step) (p-2)
  change quarter (p-2+1)=quarter (p-2)+(p-2+4)/4 at step
  rw [show p-2+1=p+1-2 by omega,show p-2+4=p+2 by omega] at step
  rw [ceiling_above k (p+1) three (by omega),ceiling_above k p three above,step,
    show p+1-base k=(p-base k)+1 by omega]
  ring

private theorem global_balance (k : Nat) (three : 3≤k) :
    6*ceiling k (8*k-3)+2*k*(2*((k-2)%6)+3)=(8*k-3)*(8*k-4) := by
  have high : base k≤8*k-3 := by unfold base;omega
  have div : (8*k-3-2)/4=2*k-2 := by omega
  have rem : (8*k-3-2)%4=3 := by omega
  have q : quarter (8*k-3-2)=(2*k-1)*(4*k-1) := by
    change ((8*k-3-2)/4+1)*(2*((8*k-3-2)/4)+(8*k-3-2)%4)=_
    rw [div,rem]
    congr 1 <;> omega
  have length : 8*k-3-base k=4*k := by unfold base;omega
  rw [ceiling_above k (8*k-3) three high,q,length,quarter_base k three]
  let C:=offset k
  let r:=(k-2)%6
  have division : k=6*C+2+r := by dsimp [C,r,offset];omega
  change 6*((2*k-1)*(4*k-1)+C*(4*k)+(k-1)*(2*k-1))+2*k*(2*r+3)=_
  have a : 2*k-1=12*C+3+2*r := by omega
  have b : 4*k-1=24*C+7+4*r := by omega
  have c : k-1=6*C+1+r := by omega
  have d : 8*k-3=48*C+13+8*r := by omega
  have e : 8*k-4=48*C+12+8*r := by omega
  rw [a,b,c,d,e,division]
  ring

private theorem small_actual_bound {N k : Nat} (three : 3≤k)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (blue : Fin 3) (cycleFree : ¬MonochromaticCycle (2*k) colour)
    (xs : List (Fin N)) (distinct : xs.Nodup) (small : xs.length≤base k) :
    (colourGraph colour symmetric blue).edgeCountIn xs≤ceiling k xs.length := by
  let G:=colourGraph colour symmetric blue
  let labels : Fin xs.length → Fin N:=fun i=>xs[i.val]
  have injective : Function.Injective labels := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  have avoid : ¬ContainsExact (G.induced labels) (2*k) := by
    intro cycle
    obtain ⟨vertices,nd,edges⟩:=exact_cycle_of_induced G labels injective cycle
    exact cycleFree ⟨vertices,nd,blue,fun i=>(edges i).2⟩
  have bound:=ExactEvenSmallOrders.exact_cycle_free_bound (G.induced labels) three small avoid
  have enumerated : (List.finRange xs.length).map labels=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,labels]
      rfl
  rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,enumerated] at bound
  simpa only [ceiling,if_pos small] using bound

structure Core {N : Nat} (k : Nat) (colour : Erdos556.EdgeColouring N)
    (symmetric : ∀x y,colour x y=colour y x) (blue : Fin 3) where
  vertices : List (Fin N)
  distinct : vertices.Nodup
  lower : 4*k-2≤vertices.length
  upper : vertices.length≤N
  above : ceiling k vertices.length<(colourGraph colour symmetric blue).edgeCountIn vertices
  proper : ∀xs : List (Fin N),xs.Nodup → xs.length<vertices.length →
    (colourGraph colour symmetric blue).edgeCountIn xs≤ceiling k xs.length
  minimum : ∀x∈vertices,(vertices.length+1)/4+(offset k+1)≤
    (colourGraph colour symmetric blue).degreeIn vertices x

def coreGraph {N k : Nat} {colour : Erdos556.EdgeColouring N}
    {symmetric : ∀x y,colour x y=colour y x} {blue : Fin 3}
    (H : Core k colour symmetric blue) : SimpleGraph ↥({v : Fin N | v∈H.vertices}) :=
  (InitialCoreConnectivity.actualGraph (colourGraph colour symmetric blue)).induce {v|v∈H.vertices}

theorem core_degree {N k : Nat} {colour : Erdos556.EdgeColouring N}
    {symmetric : ∀x y,colour x y=colour y x} {blue : Fin 3}
    (H : Core k colour symmetric blue) (v : ↥({x : Fin N | x∈H.vertices})) :
    (H.vertices.length+1)/4+(offset k+1)≤TwoPathExtension.degree (coreGraph H).Adj v := by
  unfold coreGraph
  rw [ActualCoreComponents.family_degree (colourGraph colour symmetric blue) H.vertices H.distinct v]
  exact H.minimum v.val v.property

theorem recruit {k : Nat} (large : 116≤k)
    (colour : Erdos556.EdgeColouring (8*k-3)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*k) colour) :
    ∃blue : Fin 3,Nonempty (Core k colour symmetric blue) := by
  classical
  let N:=8*k-3
  let G:=fun c : Fin 3=>colourGraph colour symmetric c
  have balance:=global_balance k (by omega)
  have partition:=DominantColourDensity.actual_edge_partition colour symmetric
  have positive : 0<2*k*(2*((k-2)%6)+3):=Nat.mul_pos (by omega) (by omega)
  have dominant : ∃blue : Fin 3,ceiling k N<(G blue).edgeCount := by
    by_cases zero : ceiling k N<(G 0).edgeCount
    · exact ⟨0,zero⟩
    by_cases one : ceiling k N<(G 1).edgeCount
    · exact ⟨1,one⟩
    refine ⟨2,?_⟩
    have predecessor : 8*k-3-1=8*k-4 := by omega
    rw [predecessor] at partition
    change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=_ at partition
    change 6*ceiling k N+2*k*(2*((k-2)%6)+3)=_ at balance
    omega
  obtain ⟨blue,density⟩:=dominant
  let P (s : Nat):=∃xs : List (Fin N),xs.Nodup ∧ xs.length=s ∧ ceiling k s<(G blue).edgeCountIn xs
  have existsCore : ∃s,P s := by
    refine ⟨N,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rwa [Graph.edgeCountIn_finRange]
  let s:=Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩:=Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling k s<(G blue).edgeCountIn vertices at above
  have proper : ∀xs : List (Fin N),xs.Nodup → xs.length<s →
      (G blue).edgeCountIn xs≤ceiling k xs.length := by
    intro xs nd shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min existsCore shorter ⟨xs,nd,rfl,excess⟩
  have lower : 4*k-2≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound:=small_actual_bound (by omega : 3≤k) colour symmetric blue cycleFree vertices distinct
      (by unfold base;omega)
    change (G blue).edgeCountIn vertices≤ceiling k vertices.length at bound
    rw [size] at bound
    omega
  have upper : s≤N := by
    have bound:=distinct.length_le_of_subset
      (show vertices⊆List.finRange N from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀x∈vertices,(s+1)/4+(offset k+1)≤(G blue).degreeIn vertices x := by
    intro x hx
    have erased:=proper (vertices.erase x) (distinct.erase x)
      (by rw [List.length_erase_of_mem hx,size];omega)
    have lengthStep : (vertices.erase x).length+1=s := by rw [List.length_erase_of_mem hx,size];omega
    have step:=ceiling_step k (vertices.erase x).length (by omega) (by unfold base;omega)
    rw [lengthStep] at step
    have division : ((vertices.erase x).length+2)/4=(s+1)/4 := by omega
    rw [division] at step
    have deletion:=(G blue).edgeCountIn_erase hx
    omega
  exact ⟨blue,⟨⟨vertices,distinct,by omega,by simpa only [size] using upper,by simpa only [size] using above,
    by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩⟩

#check recruit
#print axioms recruit
#check core_degree
#print axioms core_degree
end Erdos556External.EvenRelaxedCore116
