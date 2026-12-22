module
import all OddLowerSingle
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.ActualCoreComponents
namespace Erdos556External.OddBelow
open Erdos556 RamseyC9 EdgeDeficitBudget OddSmallSelection OddLower
open HamiltonConnectedClosure HamiltonConnectedOre
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u
open SimpleGraph in
private theorem whole {T : Type u} [Fintype T] (G : SimpleGraph T)
    (good : Finset T) (size : Fintype.card T=35) (many : Fintype.card T≤good.card+8)
    (minDegree : ∀ x,10≤G.degree x)
    (high : ∀ x∈good,18≤G.degree x) :
    ∃ f : Fin (Fintype.card T) ≃ T, ∀ i,G.Adj (f i) (f (Erdos556.next i)) := by
  classical
  have room : 2≤Fintype.card T := by omega
  have admissible (H : SimpleGraph T) (inside : G≤H)
      (someMissing : ¬∀ u v : T,u≠v → H.Adj u v) :
      ∃ u v : T,u≠v ∧ ¬H.Adj u v ∧ Fintype.card T+1≤H.degree u+H.degree v := by
    have minH (x : T) : 10≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
    by_cases clique : ∀ x∈good,∀ y∈good,x≠y → H.Adj x y
    swap
    · push Not at clique
      obtain ⟨x,hx,y,hy,different,missing⟩ := clique
      have xle : G.degree x≤H.degree x := G.degree_le_of_le inside
      have yle : G.degree y≤H.degree y := G.degree_le_of_le inside
      have xa := Nat.mul_le_mul_left 2 xle
      have ya := Nat.mul_le_mul_left 2 yle
      have gx := high x hx
      have gy := high y hy
      exact ⟨x,y,different,missing,by omega⟩
    by_cases joined : ∀ x∈good,∀ y : T,y∉good → H.Adj x y
    swap
    · push Not at joined
      obtain ⟨x,hx,y,hy,noEdge⟩ := joined
      have broad : good.erase x ⊆ H.neighborFinset x := by
        intro z hz
        have mem := Finset.mem_erase.mp hz
        exact (H.mem_neighborFinset _ _).mpr (clique x hx z mem.2 mem.1.symm)
      have count := Finset.card_le_card broad
      rw [Finset.card_erase_of_mem hx,card_neighborFinset_eq_degree] at count
      have floor := minH y
      exact ⟨x,y,fun same=>hy (same ▸ hx),noEdge,by omega⟩
    push Not at someMissing
    obtain ⟨x,y,different,absent⟩ := someMissing
    have outsideX : x∉good := by
      intro hx
      by_cases hy : y∈good
      · exact absent (clique x hx y hy different)
      exact absent (joined x hx y hy)
    have outsideY : y∉good := fun hy=>absent (joined y hy x outsideX).symm
    have stock {v : T} (out : v∉good) : good.card≤H.degree v := by
      rw [←card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun z hz=>(H.mem_neighborFinset _ _).mpr (joined z hz v out).symm)
    have gx := stock outsideX
    have gy := stock outsideY
    exact ⟨x,y,different,absent,by omega⟩
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0<good.card by omega)
  have count := minDegree x
  rw [←G.card_neighborFinset_eq_degree] at count
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<(G.neighborFinset x).card by omega)
  have edge := (G.mem_neighborFinset _ _).mp hy
  obtain ⟨path⟩ := prescribed G room x y edge.ne admissible
  refine ⟨path.vertex,?_⟩
  intro i
  by_cases close : i.val+1=Fintype.card T
  · have last : i=⟨Fintype.card T-1,by omega⟩ := Fin.ext (by dsimp;omega)
    have first : Erdos556.next i=⟨0,by omega⟩ := by
      apply Fin.ext
      change (i.val+1)%(Fintype.card T)=0
      rw [close,Nat.mod_self]
    rw [first,last,path.ends,path.starts]
    exact edge.symm
  have next : Erdos556.next i=⟨i.val+1,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [next]
  exact path.edge _ _

variable {m : Nat} {c : Col m} {b : Fin 3}

theorem hamilton (sym : ∀ x y,c x y=c y x) (free : ¬MonochromaticCycle (2*m+1) c)
    (eq : m=17) (U : Finset (V m)) (size : U.card=35)
    (least : ∀ x∈U,(missing (colourGraph c sym b)).degreeIn U.toList x≤24)
    (few : (U.filter fun x=>17≤(missing (colourGraph c sym b)).degreeIn U.toList x).card≤8) :
    False := by
  classical
  let G := colourGraph c sym b
  let M := missing G
  let T := ↥{v : V m | v∈U.toList}
  let H : SimpleGraph T := (InitialCoreConnectivity.actualGraph G).induce {v | v∈U.toList}
  let bad (x : V m) : Prop := 17≤M.degreeIn U.toList x
  let good := (Finset.univ : Finset T).filter fun x=>¬bad x.val
  have card : Fintype.card T=35 := by
    have same : Fintype.card T=Fintype.card {v : V m // v∈U.toList} :=
      Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_order _ U.nodup_toList,Finset.length_toList,size]
  have inU (v : T) : v.val∈U := Finset.mem_toList.mp v.property
  have total (v : T) : H.degree v+M.degreeIn U.toList v.val=34 := by
    have deg : TwoPathExtension.degree H.Adj v=G.degreeIn U.toList v.val :=
      ActualCoreComponents.family_degree G _ U.nodup_toList v
    have actual : H.degree v=G.degreeIn U.toList v.val := by
      rw [←deg,TwoPathExtension.degree]
      exact (H.card_neighborSet_eq_degree v).symm.trans (Fintype.card_congr (Equiv.refl _))
    have all := degrees_partition G U.toList v.val
    have trimmed : U.toList.toFinset.filter (fun y=>v.val≠y)=U.erase v.val := by
      ext w
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_toList,Finset.mem_erase]
      exact ⟨fun h=>⟨h.2.symm,h.1⟩,fun h=>⟨h.2,h.1.symm⟩⟩
    rw [←U.nodup_toList.card_eq_countP (P:=fun y=>v.val≠y),trimmed,
      Finset.card_erase_of_mem (inU v),size] at all
    rw [actual]
    exact all
  have bound : Fintype.card T≤good.card+8 := by
    have split := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset T))
      (fun v=>bad v.val)
    rw [Finset.card_univ] at split
    have sub : (Finset.univ.filter fun v : T=>bad v.val).card≤(U.filter bad).card :=
      Finset.card_le_card_of_injOn (fun v=>v.val)
        (fun v h=>Finset.mem_filter.mpr ⟨inU v,(Finset.mem_filter.mp h).2⟩)
        (fun _ _ _ _ h=>Subtype.ext h)
    change (U.filter bad).card≤8 at few
    unfold good
    omega
  have lo (v : T) : 10≤H.degree v := by
    have f := total v
    have g : M.degreeIn U.toList v.val≤24 := least _ (inU v)
    omega
  have hi (v : T) (h : v∈good) : 18≤H.degree v := by
    have f := total v
    have g : ¬17≤M.degreeIn U.toList v.val := (Finset.mem_filter.mp h).2
    omega
  obtain ⟨f,edges⟩ := whole H good card bound lo hi
  apply free
  rw [show 2*m+1=Fintype.card T by omega]
  exact ⟨fun i=>(f i).val, fun _ _ h=>f.injective (Subtype.ext h),b,fun i=>(edges i).2⟩

#print axioms hamilton
end Erdos556External.OddBelow
