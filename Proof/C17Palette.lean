module
public meta import Lean.PrivateName
import all C17WideShore
import all Erdos556External.CliqueInsertion
import all C17Blocks
import all SmallStableCap
import all OddEarClosure
import all Erdos556External.AnchorRepresentativeIndependence
import all OddRectangleBook
import all Erdos556External.ActualInitialPaths
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.InitialCoreConnectivity
import all C13TriangleBook
import all OddContactStrong
import all Erdos556.RamseyBridge
import all ShortBicycleGrowth
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.C17Pair
open Erdos556 RamseyC9 C17WideShore
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {colour : Erdos556.EdgeColouring 65} {sym : ∀ x y,colour x y=colour y x}
  {c d : Fin 3} {G : Graph 65} {A B : Finset V}

noncomputable def missing (G : Graph 65) (A B : Finset V) :=
  (A ×ˢ B).filter (fun e=>¬G.Adj e.1 e.2)

structure Cut (G : Graph 65) where
  a : Finset V
  b : Finset V
  left : Free G a
  right : Free G b
  apart : Disjoint a b
  lower : 48≤a.card+b.card
  small : a.card≤28
  thin : b.card≤28
  budget : G.edgeCount+(missing G a b).card≤700

theorem exact_count (left : Free G A) (right : Free G B) (sep : Disjoint A B) :
    G.edgeCountIn (A∪B).toList+(missing G A B).card=A.card*B.card := by
  have marked : ((A ×ˢ B).filter (fun e=>G.Adj e.1 e.2)).card=
      (A.toList.map (G.degreeIn B.toList)).sum := by
    rw [←List.sum_toFinset _ A.nodup_toList,Finset.toList_toFinset]
    calc
      _ = ∑ e ∈ A ×ˢ B,if G.Adj e.1 e.2 then 1 else 0 := by rw [← Finset.sum_filter];simp
      _ = _ := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
        have eq : (B.toList.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn B.toList x :=
          B.nodup_toList.card_eq_countP
        rwa [Finset.toList_toFinset] at eq
  have part : (A.toList++B.toList).Perm (A∪B).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨A.nodup_toList,B.nodup_toList,fun x hx y hy e=>Finset.disjoint_left.mp sep
        (Finset.mem_toList.mp hx) (e.symm ▸ Finset.mem_toList.mp hy)⟩) (Finset.nodup_toList _)).mpr
    simp
  have edge:=G.edgeCountIn_perm part
  have lz:=CutEdgeBudget.independent_edges_zero G A.toList
    (fun x hx y hy=>left x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy))
  have rz:=CutEdgeBudget.independent_edges_zero G B.toList
    (fun x hx y hy=>right x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy))
  rw [Graph.edgeCountIn_append,lz,rz,Nat.zero_add,←marked] at edge
  rw [←edge]
  exact (Finset.card_filter_add_card_filter_not (s:=A ×ˢ B) (fun e=>G.Adj e.1 e.2)).trans
    (Finset.card_product _ _)

theorem cell (cd : c≠d) (no : ¬MonochromaticCycle 17 colour)
    (left : Free (colourGraph colour sym c) A) (right : Free (colourGraph colour sym d) B) :
    (A∩B).card≤16 := by
  have colours : ∀ i j:Fin 3,i≠j→∃ k,k≠i ∧ k≠j:=by decide
  obtain ⟨k,kc,kd⟩:=colours c d cd
  have exactColour (x) (hx:x∈(A∩B).toList) (y) (hy:y∈(A∩B).toList) (ne:x≠y) :
      colour x y=k := by
    obtain ⟨xa,xb⟩:=Finset.mem_inter.mp (Finset.mem_toList.mp hx)
    obtain ⟨ya,yb⟩:=Finset.mem_inter.mp (Finset.mem_toList.mp hy)
    exact (CleanedBluePalette.remaining_two_colours k c d _ kc kd cd
      (fun h=>right x xb y yb ⟨ne,h⟩)).resolve_right (fun h=>left x xa y ya ⟨ne,h⟩)
  have short:=CliqueInsertion.clique_length_lt (by decide : 3≤17)
    _ (Finset.nodup_toList _) colour k exactColour no
  rw [Finset.length_toList] at short;omega

theorem arithmetic {a b c d : Nat} (sum : 31≤a+b+c+d)
    (small : a≤16) (mid : b≤16) (third : c≤16) (last : d≤16)
    (r1 : a+b≤28) (r2 : c+d≤28) (c1 : a+c≤28) (c2 : b+d≤28) :
    14≤a*d+b*c := by
  have big (x y z w : Nat) (high : 10≤x) (room : x≤16)
      (full : 31≤x+y+z+w) (first : x+y≤28) (second : x+z≤28) :
      14≤x*w+y*z := by
    have pos:=Nat.mul_le_mul_right w high
    by_cases a : 3≤w
    · omega
    let t:=3-w
    have yp : t≤y := by unfold t;omega
    have zp : t≤z := by unfold t;omega
    have loaded : t*(y+z)≤y*z+t*t := by
      obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le yp
      obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le zp
      rw [hu,hv]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm u t]
      omega
    rcases (show t=1 ∨ t=2 ∨ t=3 by unfold t;omega) with e|e|e <;>
      rw [e] at loaded <;> unfold t at e <;> omega
  by_cases qa : 10≤a
  · exact big a b c d qa small sum r1 c1
  by_cases qb : 10≤b
  · rw [Nat.add_comm]
    exact big b a d c qb mid (by omega) (by omega) c2
  by_cases qc : 10≤c
  · rw [Nat.add_comm,Nat.mul_comm b c]
    exact big c a d b qc third (by omega) (by omega) r2
  by_cases qd : 10≤d
  · rw [Nat.mul_comm a d]
    exact big d b c a qd last (by omega) (by omega) (by omega)
  by_cases high : 16≤a+d
  · have enough := Nat.mul_le_mul (show 5≤a by omega) (show 5≤d by omega)
    omega
  have enough := Nat.mul_le_mul (show 5≤b by omega) (show 5≤c by omega)
  omega

theorem count (cd : c≠d) (no : ¬MonochromaticCycle 17 colour)
    (P : Cut (colourGraph colour sym c)) (Q : Cut (colourGraph colour sym d)) :
    14≤(P.a∩Q.a).card*(P.b∩Q.b).card+(P.a∩Q.b).card*(P.b∩Q.a).card := by
  have width (S T R : Finset V) (sep : Disjoint T R) :
      (S∩T).card+(S∩R).card=(S∩(T∪R)).card := by
    have union : S∩(T∪R)=(S∩T)∪(S∩R) := by ext x;simp [and_or_left]
    rw [union,Finset.card_union_of_disjoint
      (sep.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have p1:=width P.a Q.a Q.b Q.apart
  have p2:=width P.b Q.a Q.b Q.apart
  have q1:=width Q.a P.a P.b P.apart
  have q2:=width Q.b P.a P.b P.apart
  have all:=width (Q.a∪Q.b) P.a P.b P.apart
  rw [Finset.inter_comm _ P.a,Finset.inter_comm _ P.b] at all q1 q2
  have limitL : (P.a∩(Q.a∪Q.b)).card≤28 := (Finset.card_le_card Finset.inter_subset_left).trans P.small
  have limitR : (P.b∩(Q.a∪Q.b)).card≤28 := (Finset.card_le_card Finset.inter_subset_left).trans P.thin
  have limitA : (Q.a∩(P.a∪P.b)).card≤28 := (Finset.card_le_card Finset.inter_subset_left).trans Q.small
  have limitB : (Q.b∩(P.a∪P.b)).card≤28 := (Finset.card_le_card Finset.inter_subset_left).trans Q.thin
  have amount:=Finset.card_union_add_card_inter (Q.a∪Q.b) (P.a∪P.b)
  rw [Finset.card_union_of_disjoint P.apart,Finset.card_union_of_disjoint Q.apart] at amount
  have whole : ((Q.a∪Q.b)∪(P.a∪P.b)).card≤65:=by simpa [V] using Finset.card_le_univ ((Q.a∪Q.b)∪(P.a∪P.b))
  have first:=P.lower
  have second:=Q.lower
  exact arithmetic (by omega) (cell cd no P.left Q.left) (cell cd no P.left Q.right)
    (cell cd no P.right Q.left) (cell cd no P.right Q.right) (by omega) (by omega) (by omega) (by omega)

theorem incompatible (cd : c≠d) (no : ¬MonochromaticCycle 17 colour)
    (P : Cut (colourGraph colour sym c)) (Q : Cut (colourGraph colour sym d))
    (high : 1387≤(colourGraph colour sym c).edgeCount+(colourGraph colour sym d).edgeCount) : False := by
  classical
  let X:=(P.a∩Q.a) ×ˢ (P.b∩Q.b)
  let Y:=(P.a∩Q.b) ×ˢ (P.b∩Q.a)
  let D:=X∪Y
  have sep : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    exact fun _ h k=>Finset.disjoint_left.mp Q.apart (Finset.mem_inter.mp (Finset.mem_product.mp h).1).2
      (Finset.mem_inter.mp (Finset.mem_product.mp k).1).2
  have many : 14≤D.card := by
    unfold D X Y
    rw [Finset.card_union_of_disjoint sep,Finset.card_product,Finset.card_product]
    exact count cd no P Q
  let Z:=missing (colourGraph colour sym c) P.a P.b
  let W:=missing (colourGraph colour sym d) Q.a Q.b
  let embed (e : V×V) := if e.1∈Q.a then e else e.swap
  have coords {e} (h : e∈D) : (e.1∈P.a ∧ e.2∈P.b) ∧
      (embed e).1∈Q.a ∧ (embed e).2∈Q.b := by
    rcases Finset.mem_union.mp h with hx|hy
    · obtain ⟨u,v⟩:=Finset.mem_product.mp hx
      obtain ⟨p,q⟩:=Finset.mem_inter.mp u
      obtain ⟨p',q'⟩:=Finset.mem_inter.mp v
      simpa [embed,q] using (show (e.1∈P.a ∧ e.2∈P.b) ∧ e.1∈Q.a ∧ e.2∈Q.b from ⟨⟨p,p'⟩,q,q'⟩)
    obtain ⟨u,v⟩:=Finset.mem_product.mp hy
    obtain ⟨p,q⟩:=Finset.mem_inter.mp u
    obtain ⟨p',q'⟩:=Finset.mem_inter.mp v
    have ne:e.1∉Q.a:=fun h=>Finset.disjoint_left.mp Q.apart h q
    simpa [embed,ne] using (show (e.1∈P.a ∧ e.2∈P.b) ∧ e.2∈Q.a ∧ e.1∈Q.b from ⟨⟨p,p'⟩,q',q⟩)
  have inv (e) (h:e∈D) :
      (if (embed e).1∈P.a then embed e else (embed e).swap)=e := by
    obtain ⟨⟨p,p'⟩,_⟩:=coords h
    have neg:e.2∉P.a:=fun z=>Finset.disjoint_left.mp P.apart z p'
    unfold embed;split <;>simp [neg]
  have inj : Set.InjOn embed (↑(D \ Z)) := by
    intro e he u hu eq
    have y:=inv e (Finset.mem_sdiff.mp he).1
    rw [eq] at y
    exact y.symm.trans (inv u (Finset.mem_sdiff.mp hu).1)
  have sub : (D \ Z).image embed⊆W := by
    intro z hz
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨old,clear⟩:=Finset.mem_sdiff.mp he
    obtain ⟨p,q⟩:=coords old
    have red : (colourGraph colour sym c).Adj e.1 e.2 := by
      by_contra bad
      exact clear (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr p,bad⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr q,?_⟩
    intro other
    have green : (colourGraph colour sym d).Adj e.1 e.2 := by
      unfold embed at other;split at other
      · exact other
      exact (colourGraph colour sym d).symmetric other
    exact cd (red.2.symm.trans green.2)
  have countE:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at countE
  have budget:=Finset.card_sdiff_add_card_inter D Z
  have inZ : (D∩Z).card≤Z.card:=Finset.card_le_card Finset.inter_subset_right
  have pc : (colourGraph colour sym c).edgeCount+Z.card≤700:=P.budget
  have qc : (colourGraph colour sym d).edgeCount+W.card≤700:=Q.budget
  omega

#print axioms exact_count
#print axioms incompatible
end Erdos556External.C17Pair

namespace Erdos556External.C17Front
open Erdos556 RamseyC9 C17WideShore C17Pair C17Blocks ExteriorBlockReduction
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

variable {colour : Erdos556.EdgeColouring 65} {sym : ∀ x y,colour x y=colour y x}
  {c : Fin 3} {G : Graph 65}

def Limit : Prop :=
  ∀ {G : Graph 65} {A B E : Finset V} {f : V→V}, Frame G A B E f →
  A.card=25 → B.card=24 → ¬ContainsExact G 17 →
  G.edgeCount≤G.edgeCountIn (A∪B).toList+100

theorem stable (colour : Erdos556.EdgeColouring 65) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (no : ¬MonochromaticCycle 17 colour)
    (L : List V) (nd : L.Nodup)
    (clear : ∀ x∈L,∀ y∈L,x≠y→colour x y≠c) : L.length≤28 := by
  have colours : ∀ a:Fin 3,∃ b d : Fin 3,a≠b ∧ a≠d ∧ b≠d:=by decide
  obtain ⟨g,b,cg,cb,gb⟩:=colours c
  exact SmallStableCap.stable_cap (by decide : 7≤8) (by decide)
    colour sym c g b cg cb gb no L nd clear

theorem absent (no : ¬MonochromaticCycle 17 colour) :
    ¬ContainsExact (colourGraph colour sym c) 17 := by
  rintro ⟨C,once,rim⟩
  exact no ⟨C,once,c,fun i=>(rim i).2⟩

theorem cap (lim : Limit) (free : ¬ContainsExact G 17)
    {A B E : Finset V} {f : V→V} (F : Frame G A B E f)
    (big : 48≤A.card+B.card)
    (costBound : G.edgeCount≤G.edgeCountIn (A∪B).toList+cost (A.card+B.card)) :
    G.edgeCount+(missing G A B).card≤700 := by
  have exactTotal:=exact_count F.left F.right F.sep
  have high:=no51 F
  have fee:=F.total
  have quarter:=BalancedCutProduct.product_cap A.card B.card
  rcases (show A.card+B.card=48 ∨ A.card+B.card=49 ∨ A.card+B.card=50 by omega) with low|mid|top
  · rw [low] at quarter costBound
    rw [show cost 48=123 by decide] at costBound
    omega
  · rw [mid] at quarter
    by_cases a : 26≤A.card
    · have bound:=extra F a
      omega
    by_cases b : 26≤B.card
    · have bound:=extra (flip F) b
      rw [Finset.union_comm] at bound
      omega
    rcases (show A.card=25 ∨ B.card=25 by omega) with h | h
    · have exactFee:=lim F h (by omega) free
      omega
    have exactFee:=lim (flip F) h (by omega) free
    rw [Finset.union_comm] at exactFee
    omega
  rw [top] at quarter
  by_cases a : 26≤A.card
  · have bound:=extra F a
    omega
  by_cases b : 26≤B.card
  · have bound:=extra (flip F) b
    rw [Finset.union_comm] at bound
    omega
  exact (no25 F (by omega) (by omega)).elim

theorem from_block (lim : Limit) (no : ¬MonochromaticCycle 17 colour)
    (T : VertexSubset 65) (big : 48≤T.order)
    (balance : (colourGraph colour sym c).edgeCount ≤
      ((colourGraph colour sym c).induced T.vertex).edgeCount + cost T.order)
    (anchors : Anchored (colourGraph colour sym c) T)
    (bip : ((colourGraph colour sym c).induced T.vertex).Bipartite) :
    Nonempty (Cut (colourGraph colour sym c)) ∧ (colourGraph colour sym c).edgeCount≤700 := by
  classical
  let H:=colourGraph colour sym c
  obtain ⟨part,proper⟩:=bip
  let L:=(List.finRange T.order).map T.vertex
  let side (i : Bool):=L.toFinset.filter (fun x=>∃ j,T.vertex j=x ∧ part j=i)
  have mem (x) (i) : x∈side i ↔ ∃ j,T.vertex j=x ∧ part j=i := by
    refine ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨?_,h⟩⟩
    obtain ⟨j,e,_⟩:=h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,List.mem_finRange _,e⟩)
  have independent (i) : Free H (side i) := by
    intro x hx y hy e
    obtain ⟨a,rfl,h⟩:=(mem _ _).mp hx
    obtain ⟨b,rfl,k⟩:=(mem _ _).mp hy
    exact proper a b e (h.trans k.symm)
  let A:=side false
  let B:=side true
  let E:=L.toFinsetᶜ
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,h1,h2⟩:=(mem _ _).mp hx
    obtain ⟨b,k1,k2⟩:=(mem _ _).mp hy
    have same:=T.injective (h1.trans k1.symm)
    have diff:=h2.symm.trans ((congrArg part same).trans k2)
    contradiction
  have cover : A∪B=L.toFinset := by
    ext x
    constructor
    · intro h
      exact (Finset.mem_union.mp h).elim (fun u=>(Finset.mem_filter.mp u).1)
        (fun u=>(Finset.mem_filter.mp u).1)
    intro h
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
    cases hp:part j
    · exact Finset.mem_union_left _ ((mem _ _).mpr ⟨j,rfl,hp⟩)
    exact Finset.mem_union_right _ ((mem _ _).mpr ⟨j,rfl,hp⟩)
  have inside {x} (h:x∈A∪B) : x∈L :=List.mem_toFinset.mp (cover ▸ h)
  have out {x} (h:x∈E) : x∉L :=fun u=>Finset.mem_compl.mp h (List.mem_toFinset.mpr u)
  have nd : L.Nodup:=(List.nodup_finRange _).map T.injective
  have size : A.card+B.card=T.order := by
    rw [← Finset.card_union_of_disjoint sep,cover,List.toFinset_card_of_nodup nd]
    simp [L]
  obtain ⟨f,edges,touch⟩:=anchors
  have F : Frame H A B E f := {
    left:=independent false
    right:=independent true
    sep:=sep
    off:=by rw [cover];exact disjoint_compl_right
    total:=by
      rw [← Finset.card_union_of_disjoint sep,cover]
      simp [E,V]
    anchored:=fun x hx y hy e=>edges x (out hx) y (out hy) e
    touch:=fun x hx y hy e=>touch x (out hx) y (inside hy) e
    stable:=by
      intro U free
      have estimate:=stable colour sym c no U.toList U.nodup_toList (by
        intro x hx y hy ne e
        exact free _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy) ⟨ne,e⟩)
      rwa [Finset.length_toList] at estimate
    clear:=clear no }
  have partEq : (A∪B).toList.Perm L := by
    rw [cover]
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) nd).mpr (by simp)
  have costBound : H.edgeCount≤H.edgeCountIn (A∪B).toList+cost (A.card+B.card) := by
    rw [size,H.edgeCountIn_perm partEq]
    rw [← (H.induced T.vertex).edgeCountIn_finRange,H.edgeCountIn_induced] at balance
    exact balance
  have budget:=cap lim (absent no) F (by omega) costBound
  exact ⟨⟨⟨A,B,F.left,F.right,F.sep,by omega,F.stable _ F.left,F.stable _ F.right,by omega⟩⟩,by omega⟩

def Useful (H : Graph 65) : Prop := 690≤H.edgeCount ∧
    ∃ T : VertexSubset 65,48≤T.order ∧ (H.induced T.vertex).IsTwoConnected ∧
      ¬(H.induced T.vertex).Bipartite

macro "colour65CountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.ColourGraphs name.getId))

private def count65 (colour : Erdos556.EdgeColouring 65) (c : Fin 3) : Nat :=
  ((edgePairs 65).map fun edge=>colour edge.1 edge.2).count c

private theorem edges65 : (edgePairs 65).length=2080 := by decide +kernel

private theorem count_correct (colour : Erdos556.EdgeColouring 65)
    (symm : ∀ u v,colour u v=colour v u) (c : Fin 3) :
    (colourGraph colour symm c).edgeCount=count65 colour c := by
  classical
  unfold Graph.edgeCount count65
  rw [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro edge member
  simp [colourGraph,Fin.ne_of_lt (edgePairs_lt_of_mem member)]


theorem select (lim : Limit) (colour : Erdos556.EdgeColouring 65)
    (sym : ∀ x y,colour x y=colour y x) (no : ¬MonochromaticCycle 17 colour) :
    ∃ c,Useful (colourGraph colour sym c) := by
  classical
  by_contra! failed
  let H:=colourGraph colour sym
  have branch (c : Fin 3) (above : 690≤(H c).edgeCount) :
      Nonempty (Cut (H c)) ∧ (H c).edgeCount≤700 := by
    obtain ⟨T,big,two,fee,anchors⟩:=C17Blocks.large (G:=H c) (by omega) (absent no)
    have bip : ((H c).induced T.vertex).Bipartite :=
      Classical.byContradiction (fun neg=>failed c ⟨above,T,big,two,neg⟩)
    exact from_block lim no T big fee anchors bip
  have upper (c : Fin 3) : (H c).edgeCount≤700 := by
    by_cases low : 690≤(H c).edgeCount
    · exact (branch c low).2
    omega
  have pair (c d : Fin 3) (cd : c≠d) (total : 1387≤(H c).edgeCount+(H d).edgeCount)
      (l : 690≤(H c).edgeCount) (r : 690≤(H d).edgeCount) : False := by
    obtain ⟨L⟩:=(branch c l).1
    obtain ⟨R⟩:=(branch d r).1
    exact incompatible cd no L R total
  have total := (colour65CountFact% RamseyC9.count_colours)
    ((edgePairs 65).map fun edge=>colour edge.1 edge.2)
  rw [List.length_map,edges65] at total
  change count65 colour 0+count65 colour 1+count65 colour 2=2080 at total
  rw [←count_correct colour sym,←count_correct colour sym,←count_correct colour sym] at total
  change (H 0).edgeCount+(H 1).edgeCount+(H 2).edgeCount=2080 at total
  have a:=upper 0
  have b:=upper 1
  have c:=upper 2
  by_cases x : (H 0).edgeCount≤(H 1).edgeCount ∧ (H 0).edgeCount≤(H 2).edgeCount
  · exact pair 1 2 (by decide) (by omega) (by omega) (by omega)
  by_cases y : (H 1).edgeCount≤(H 2).edgeCount
  · exact pair 0 2 (by decide) (by omega) (by omega) (by omega)
  exact pair 0 1 (by decide) (by omega) (by omega) (by omega)

#print axioms from_block
#print axioms select
end Erdos556External.C17Front

namespace Erdos556External.C17DoubleLayer
open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget MultipleLayerBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {colour : Erdos556.EdgeColouring 65} {blue : Fin 3} {k : Nat}

structure Seed (colour : Erdos556.EdgeColouring 65) (blue : Fin 3) (k : Nat) where
  sides : Bool → List (Fin 65)
  once : (pool sides).Nodup
  independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y→colour x y≠blue
  paths : ExactPaths (fun x y=>colour x y=blue) sides k 15

structure Data (colour : Erdos556.EdgeColouring 65) (sym : ∀ x y,colour x y=colour y x) (blue : Fin 3) where
  absent : ¬MonochromaticCycle 17 colour
  stable : ∀ xs : List (Fin 65),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤28
  dense : 690≤(colourGraph colour sym blue).edgeCount
  n : Nat
  large : 48≤n
  B : Graph n
  two : B.IsTwoConnected
  nonbip : ¬B.Bipartite
  embed : Fin n ↪ Fin 65
  subgraph : ∀ x y,B.Adj x y→colour (embed x) (embed y)=blue

variable {sym : ∀ x y,colour x y=colour y x}

noncomputable def Seed.order (A : Seed colour blue k) := (pool A.sides).length
noncomputable def Seed.rest (A : Seed colour blue k) := exterior A.sides
noncomputable def Seed.more (A : Seed colour blue k) := additions A.sides colour blue

theorem Seed.broad (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤14) :
    A.order≤51 := by
  exact Nat.le_of_lt_succ (ActualLargeCutExclusion.order_bound (m:=8) (by decide)
    A.sides A.once colour sym blue A.independent A.paths small (by decide) D.absent D.stable)

theorem Seed.apart (A : Seed colour blue k) : ∀ i,∀ x∈A.sides i,∀ y∈A.sides (!i),x≠y := by
  intro i x hx y hy
  cases i
  · exact (List.nodup_append.mp A.once).2.2 x hx y hy
  exact ((List.nodup_append.mp A.once).2.2 y hy x hx).symm

noncomputable def Seed.next (A : Seed colour blue k) (D : Data colour sym blue)
    (small : k≤12) : Seed colour blue (k+2) := by
  have distinct (i : Bool) : (A.sides i).Nodup := by
    cases i
    · exact (List.nodup_append.mp A.once).1
    exact (List.nodup_append.mp A.once).2.1
  have C := clean_actual_layers (m:=8) (by decide) A.sides colour sym blue A.paths
    distinct A.apart A.independent (by decide) D.absent 1 (by omega)
  exact ⟨grown A.sides A.more,List.nodup_append.mpr ⟨C.1 false,C.1 true,C.2.1 false⟩,
    C.2.2.1,C.2.2.2⟩

theorem Seed.size (A : Seed colour blue k) : A.order+A.rest.length=65 := by
  have eq := (exterior_partition A.sides A.once).length_eq
  simpa only [Seed.order,Seed.rest,List.length_append,List.length_finRange] using eq

theorem Seed.step (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12) :
    (A.next D small).order=A.order+(pool A.more).length := by
  change (pool (grown A.sides A.more)).length=(pool A.sides).length+(pool A.more).length
  simp only [pool,grown,List.length_append]
  omega

theorem Seed.at_least_two (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 19≤A.order) :
    ∃ a b,D.embed a∈pool A.sides ∧ D.embed b∈pool A.sides ∧ a≠b := by
  classical
  let I := Finset.univ.map D.embed
  let Z := (pool A.sides).toFinset
  have size : Z.card=A.order := List.toFinset_card_of_nodup A.once
  have sz : I.card=D.n := by simp [I]
  have add := Finset.card_union_add_card_inter I Z
  have upper : (I∪Z).card≤65 := by simpa using Finset.card_le_univ (I∪Z)
  have large := D.large
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(I∩Z).card)
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hx).1
  obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp hy).1
  exact ⟨a,b,List.mem_toFinset.mp (Finset.mem_inter.mp hx).2,
    List.mem_toFinset.mp (Finset.mem_inter.mp hy).2,fun e=>diff (congrArg D.embed e)⟩

theorem Seed.deficit (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 19≤A.order) :
    ∃ p,p<A.rest.length ∧ 17<k+(p+2) ∧
      (colourGraph colour sym blue).edgeCountIn A.rest≤OddEarBudget.loss A.rest.length p := by
  obtain ⟨a,b,ha,hb,ab⟩ := A.at_least_two D enough
  exact OddEarSaturation.deficit sym D.absent (by decide) A.paths A.independent D.two D.nonbip
    D.embed D.subgraph a b ha hb ab

theorem cut_bound (A : Bool → List (Fin 65))
    (free : ∀ i,∀ x∈A i,∀ y∈A i,x≠y→colour x y≠blue)
    (sym : ∀ x y,colour x y=colour y x) :
    (colourGraph colour sym blue).edgeCountIn (pool A)≤(pool A).length*(pool A).length/4 := by
  have cap := CutEdgeBudget.cut_edges_le (colourGraph colour sym blue) (A false) (A true)
    (fun x hx y hy e=>free false x hx y hy e.1 e.2)
    (fun x hx y hy e=>free true x hx y hy e.1 e.2)
  unfold pool
  rw [List.length_append]
  exact cap.trans (BalancedCutProduct.product_cap _ _)

theorem Seed.permute (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12) :
    (pool (A.next D small).sides).Perm (pool A.more++pool A.sides) := by
  change ((A.sides false++A.more false)++(A.sides true++A.more true)).Perm
    ((A.more false++A.more true)++(A.sides false++A.sides true))
  have switch (x y z : List (Fin 65)) : (x++(y++z)).Perm (y++(x++z)) :=
    by simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=x) (l₂:=y)).append_right z
  simp only [List.append_assoc]
  refine (switch _ _ _).trans (List.Perm.append_left _ ?_)
  exact ((List.perm_append_comm (l₁:=A.sides false) (l₂:=A.sides true++A.more true))).trans
    (by rw [List.append_assoc]; exact (switch _ _ _).trans (List.Perm.append_left _ List.perm_append_comm))

theorem Seed.off (A : Seed colour blue k) (x) (hx : x∈A.rest) : x∉pool A.sides :=
  ((DistinctRepresentatives.mem_available x (List.finRange 65) _).mp hx).2

theorem Seed.simple (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12)
    (x) (hx : x∈(A.next D small).rest) :
    (colourGraph colour sym blue).degreeIn (pool A.sides) x≤1 := by
  have absent := (A.next D small).off x hx
  have outside : x∉pool A.sides := fun mem=>absent
    ((A.permute D small).mem_iff.mpr (List.mem_append_right _ mem))
  apply CutEdgeBudget.simple_degree_le_one _ _ A.once
  intro a ha b hb e1 e2
  by_contra diff
  have no (i) (a1 : a∈A.sides i) (b1 : b∈A.sides i) : False := by
    have member : x∈A.more (!i) := (additions_exhaustive _ _ _ _ _).mpr
      ⟨outside,by rw [Bool.not_not];exact ⟨a,a1,b,b1,diff,e1.2,e2.2⟩⟩
    have found : x∈pool A.more := by
      cases i
      · exact List.mem_append_right _ member
      exact List.mem_append_left _ member
    exact absent ((A.permute D small).mem_iff.mpr (List.mem_append_left _ found))
  have cross := BipartiteLayerCleaning.no_opposite_touches (m:=8) (by decide) A.sides A.apart
    colour sym blue A.paths (by omega) (by decide) D.absent x outside
  rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
  · exact no false ha hb
  · exact cross false a ha b hb e1.2 e2.2
  · exact cross true a ha b hb e1.2 e2.2
  exact no true ha hb

theorem Seed.more_part (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12) :
    ((pool A.more)++(A.next D small).rest).Perm A.rest := by
  let B := A.next D small
  have split := exterior_partition B.sides B.once
  have swapped : (pool B.sides).Perm (pool A.sides++pool A.more) :=
    (A.permute D small).trans List.perm_append_comm
  have same := ((swapped.symm.append_right B.rest).trans split).trans
    (exterior_partition A.sides A.once).symm
  rw [List.append_assoc] at same
  exact (List.perm_append_left_iff _).mp same

theorem Seed.upper (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12) :
    A.order≤50 := by
  classical
  let X:=(A.sides false).toFinset
  let Y:=(A.sides true).toFinset
  let E:=A.rest.toFinset
  let H:=colourGraph colour sym blue
  have xnd : (A.sides false).Nodup:=(List.nodup_append.mp A.once).1
  have ynd : (A.sides true).Nodup:=(List.nodup_append.mp A.once).2.1
  have endp:A.rest.Nodup:=(List.nodup_append.mp
    ((exterior_partition A.sides A.once).nodup_iff.mpr (List.nodup_finRange _))).2.1
  have size : X.card+Y.card=A.order := by
    rw [show X.card=(A.sides false).length from List.toFinset_card_of_nodup xnd,
      show Y.card=(A.sides true).length from List.toFinset_card_of_nodup ynd]
    exact List.length_append.symm
  by_contra! large
  have growth:=A.step D small
  have ceiling:=(A.next D small).broad D (by omega)
  have empty : pool A.more=[]:=List.eq_nil_of_length_eq_zero (by omega)
  have rest:=A.more_part D small
  rw [empty,List.nil_append] at rest
  have unique (x) (hx:x∈A.rest) (u v) (hu:u∈pool A.sides) (hv:v∈pool A.sides)
      (a:H.Adj x u) (b:H.Adj x v) : u=v := by
    let F:=(pool A.sides).toFinset.filter (H.Adj x)
    have count : F.card=H.degreeIn (pool A.sides) x:=A.once.card_eq_countP
    exact Finset.card_le_one.mp (count.trans_le (A.simple D small x (rest.mem_iff.mpr hx)))
      u (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,a⟩)
      v (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,b⟩)
  have assignment (x) : ∃ v, (x∈A.rest →
      ((v∈pool A.sides → H.Adj x v) ∧ ∀ y∈pool A.sides,H.Adj x y→y=v)) := by
    by_cases h : ∃ v∈pool A.sides,H.Adj x v
    · obtain ⟨v,hv,e⟩:=h
      exact ⟨v,fun hx=>⟨fun _=>e,fun y hy d=>unique x hx y v hy hv d e⟩⟩
    exact ⟨x,fun hx=>⟨fun hit=>False.elim (A.off _ hx hit),fun y hy d=>False.elim (h ⟨y,hy,d⟩)⟩⟩
  choose f how using assignment
  have mem {x} (h:x∈X∪Y) : x∈pool A.sides := by
    rcases Finset.mem_union.mp h with l|r
    · exact List.mem_append_left _ (List.mem_toFinset.mp l)
    exact List.mem_append_right _ (List.mem_toFinset.mp r)
  have valid (i) : C17WideShore.Free H (A.sides i).toFinset := by
    intro x hx y hy edge
    exact A.independent i x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) edge.1 edge.2
  have thin : C17WideShore.Weak.Thin H X Y E f := {
    left:=valid false
    right:=valid true
    sep:=Finset.disjoint_left.mpr (fun _ hx hy=>A.apart false _ (List.mem_toFinset.mp hx)
      _ (List.mem_toFinset.mp hy) rfl)
    off:=Finset.disjoint_left.mpr (fun _ h k=>A.off _ (List.mem_toFinset.mp k) (mem h))
    total:=by rw [size,show E.card=A.rest.length from List.toFinset_card_of_nodup endp];exact A.size
    touch:=fun _ hx _ h e=>(how _ (List.mem_toFinset.mp hx)).2 _ (mem h) e
    anchored:=by
      intro x hx y hy xy same
      have ex:=List.mem_toFinset.mp hx
      have ey:=List.mem_toFinset.mp hy
      have active : f x∈X∪Y ∧ f y∈X∪Y:=same.elim
        (fun h=>⟨Finset.mem_union_left _ h.1,Finset.mem_union_left _ h.2⟩)
        (fun h=>⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2⟩)
      have ax:=(how _ ex).1 (mem active.1)
      have ay:=(how _ ey).1 (mem active.2)
      by_contra ne
      have impossible (i) (a:f x∈A.sides i) (b:f y∈A.sides i) : False :=
        AnchorRepresentativeIndependence.distinct_anchors_forbid_exterior_blue_edge
          (m:=8) (by decide) A.sides colour sym blue A.paths (by omega) (by decide) D.absent
          i _ _ a b ne x y (A.off _ ex) (A.off _ ey) xy.1 ax.2 ay.2 xy.2
      exact same.elim (fun h=>impossible false (List.mem_toFinset.mp h.1) (List.mem_toFinset.mp h.2))
        (fun h=>impossible true (List.mem_toFinset.mp h.1) (List.mem_toFinset.mp h.2))
    stable:=by
      intro T clear
      have cap:=D.stable T.toList T.nodup_toList (by
        intro a ha b hb ne e
        exact clear _ (Finset.mem_toList.mp ha) _ (Finset.mem_toList.mp hb) ⟨ne,e⟩)
      rwa [Finset.length_toList] at cap
    clear:=C17WideShore.clear D.absent }
  have bound:=C17WideShore.Weak.no51 thin
  omega

theorem Seed.outside_cap (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12)
    (d : Nat) (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤d+1) :
    (colourGraph colour sym blue).edgeCount ≤
      (colourGraph colour sym blue).edgeCountIn (pool A.sides) +
      A.rest.length+d*(pool A.more).length+
      (colourGraph colour sym blue).edgeCountIn A.rest := by
  let B:=A.next D small
  let H:=colourGraph colour sym blue
  have split := A.more_part D small
  have ext (x) (hx : x∈pool A.more) : x∈A.rest :=
    split.mem_iff.mp (List.mem_append_left _ hx)
  have total := (split.map (H.degreeIn (pool A.sides))).sum_eq
  rw [List.map_append,List.sum_append] at total
  have rows := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) (pool A.more) (d+1)
    (fun x hx=>high x (ext x hx))
  rw [Nat.add_mul,Nat.one_mul] at rows
  have others := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) B.rest 1
    (fun x hx=>A.simple D small x hx)
  have count := H.edgeCountIn_perm (exterior_partition A.sides A.once)
  rw [H.edgeCountIn_finRange,H.edgeCountIn_append,CutEdgeBudget.cross_symmetric] at count
  have lengths:=split.length_eq
  rw [List.length_append] at lengths
  change H.edgeCount≤H.edgeCountIn (pool A.sides)+A.rest.length+d*(pool A.more).length+
    H.edgeCountIn A.rest
  change H.edgeCountIn (pool A.sides)+H.edgeCountIn A.rest+
    (A.rest.map (H.degreeIn (pool A.sides))).sum=H.edgeCount at count
  unfold B at others
  omega


theorem Seed.intermediate (A : Seed colour blue k) (D : Data colour sym blue) (small : k≤12)
    (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤16) :
    let B := A.next D small
    let q := (pool A.more).length
    (colourGraph colour sym blue).edgeCountIn (pool B.sides) ≤
      A.order*A.order/4+q*q/4+16*q ∧
    ∀ x∈B.rest,(colourGraph colour sym blue).degreeIn (pool B.sides) x≤q+1 := by
  let B:=A.next D small
  let H:=colourGraph colour sym blue
  have inc (i) (x) (hx : x∈A.more i) : x∈B.sides i := List.mem_append_right _ hx
  have fresh (x) (hx : x∈pool A.more) : x∈A.rest :=
    (A.more_part D small).mem_iff.mp (List.mem_append_left _ hx)
  have rows := OddEarBudget.sum_cap (H.degreeIn (pool A.sides)) (pool A.more) 16
    (fun x hx=>high x (fresh _ hx))
  have old : H.edgeCountIn (pool A.sides) ≤ A.order*A.order/4 := cut_bound _ A.independent sym
  have extra := cut_bound (blue:=blue) A.more
    (fun i x hx y hy=>B.independent i x (inc i x hx) y (inc i y hy)) sym
  constructor
  · rw [H.edgeCountIn_perm (A.permute D small),H.edgeCountIn_append]
    unfold H at *
    omega
  intro x hx
  have low := A.simple D small x hx
  have few : H.degreeIn (pool A.more) x≤(pool A.more).length := List.countP_le_length
  have rewrite : H.degreeIn (pool B.sides) x =
      H.degreeIn (pool A.more) x+H.degreeIn (pool A.sides) x := by
    unfold Graph.degreeIn
    rw [←List.countP_append]
    exact (A.permute D small).countP_eq _
  exact rewrite.trans_le (Nat.add_le_add few low)

def extCap (k r : Nat) : Nat := OddEarBudget.loss r (16-k)

theorem Seed.bound (A : Seed colour blue k) (D : Data colour sym blue)
    (enough : 33≤A.order) (stage : k=4 ∨ k=6) :
    (colourGraph colour sym blue).edgeCountIn A.rest≤extCap k (65-A.order) := by
  have check : ∀ k : Fin 7,∀ r : Fin 33,∀ p : Fin 32,(k.val=4 ∨ k.val=6) →
      p.val<r.val → 17<k.val+(p.val+2) →
      OddEarBudget.loss r.val p.val≤OddEarBudget.loss r.val (16-k.val) := by
    decide +kernel
  obtain ⟨p,a,b,c⟩ := A.deficit D (by omega)
  have length:=A.size
  have total:=A.upper D (by omega)
  have cap := c.trans (check ⟨k,by omega⟩ ⟨A.rest.length,by omega⟩ ⟨p,by omega⟩ stage a b)
  rw [show 65-A.order=A.rest.length by omega,extCap]
  exact cap

def fee (s q : Nat) :=
  min (s*s/4+(65-s)+15*q+extCap 4 (65-s))
    (s*s/4+q*q/4+16*q+(65-(s+q))+q*(50-(s+q))+extCap 6 (65-(s+q)))

theorem numerical : ∀ s : Fin 51,∀ q : Fin 18,33≤s.val → s.val+q.val≤50 →
    fee s.val q.val≤689 := by decide +kernel

theorem impossible (A : Seed colour blue 4) (D : Data colour sym blue)
    (large : 33≤A.order)
    (high : ∀ x∈A.rest,(colourGraph colour sym blue).degreeIn (pool A.sides) x≤16) : False := by
  let H:=colourGraph colour sym blue
  let B:=A.next D (by decide)
  let q:=(pool A.more).length
  let u:=(pool B.more).length
  have step : B.order=A.order+q := A.step D _
  have step' : (B.next D (by decide)).order=B.order+u := B.step D _
  have top : B.order≤50 := B.upper D (by decide)
  have top' := (B.next D (by decide)).upper D (by decide)
  have limit := numerical ⟨A.order,by omega⟩ ⟨q,by omega⟩ large (show A.order+q≤50 by omega)
  have left := A.outside_cap D (by decide) 15 high
  have start : H.edgeCountIn (pool A.sides)≤A.order*A.order/4 := cut_bound _ A.independent sym
  have ra := A.bound D large (Or.inl rfl)
  have rb := B.bound D (by omega) (Or.inr rfl)
  change H.edgeCountIn B.rest≤extCap 6 (65-B.order) at rb
  have inner := A.intermediate D (by decide) high
  have right := B.outside_cap D (by decide) q inner.2
  have Bcost : H.edgeCountIn (pool B.sides)≤A.order*A.order/4+q*q/4+16*q := inner.1
  have product : q*u≤q*(50-B.order) := Nat.mul_le_mul_left _ (by omega)
  have budget : H.edgeCount≤fee A.order q := by
    have a:=A.size
    have b:=B.size
    unfold fee
    rw [←step]
    apply le_min
    · unfold q H at *;omega
    change H.edgeCount≤H.edgeCountIn (pool B.sides)+B.rest.length+q*u+
      H.edgeCountIn B.rest at right
    unfold H at *
    omega
  exact (show ¬690≤689 by decide) (D.dense.trans (budget.trans limit))

#print axioms impossible
end Erdos556External.C17DoubleLayer

namespace Erdos556External.C17StrongSeed
open Erdos556 RamseyC9 BipartiteLayerTransport ActualBipartiteLayers
open LayerRoutes C17DoubleLayer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {colour : Erdos556.EdgeColouring 65} {blue : Fin 3}
  {sym : ∀ x y,colour x y=colour y x}

def Supply (colour : Erdos556.EdgeColouring 65) (blue : Fin 3) (x : Fin 65)
    (L : List (Fin 65)) (d : Nat) : Prop :=
  ∃ F : Finset (Fin 65),d≤F.card ∧ ∀ y∈F,y∈L ∧ colour x y=blue

def Strong (A : Seed colour blue 4) : Prop :=
  ∀ i,∀ x∈A.sides i,Supply colour blue x (A.sides (!i)) 12

theorem mem (A : Seed colour blue 4) {i x} (hx : x∈A.sides i) : x∈pool A.sides := by
  cases i
  · exact List.mem_append_left _ hx
  exact List.mem_append_right _ hx

theorem size_le (A : Seed colour blue 4) (D : Data colour sym blue) (i) :
    (A.sides i).toFinset.card≤28 := by
  have once : (A.sides i).Nodup := by
    cases i
    · exact (List.nodup_append.mp A.once).1
    exact (List.nodup_append.mp A.once).2.1
  exact (List.toFinset_card_le _).trans (D.stable _ once (A.independent i))

theorem square (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i x) (hx : x∈A.sides i) :
    ∃ u∈A.sides i,u≠x ∧ ∃ a∈A.sides (!i),∃ b∈A.sides (!i),a≠b ∧
      colour x a=blue ∧ colour u a=blue ∧ colour x b=blue ∧ colour u b=blue := by
  classical
  obtain ⟨T,big,edges⟩ := stock i x hx
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  have room : (T.erase a).erase b |>.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c,hc'⟩ := room
  obtain ⟨cb,hc''⟩ := Finset.mem_erase.mp hc'
  obtain ⟨ca,hc⟩ := Finset.mem_erase.mp hc''
  have grow (a) (ha : a∈T) :
      ∃ F : Finset (Fin 65),11≤F.card ∧ F⊆(A.sides i).toFinset ∧
        ∀ z∈F,z≠x ∧ colour z a=blue := by
    obtain ⟨F,sz,links⟩ := stock _ _ (edges a ha).1
    rw [Bool.not_not] at links
    refine ⟨F.erase x,?_,?_,?_⟩
    · by_cases found : x∈F
      · rw [Finset.card_erase_of_mem found];omega
      rw [Finset.erase_eq_of_notMem found];omega
    · exact fun z hz=>List.mem_toFinset.mpr (links z (Finset.mem_erase.mp hz).2).1
    exact fun z hz=>⟨(Finset.mem_erase.mp hz).1,(sym _ _).trans (links z (Finset.mem_erase.mp hz).2).2⟩
  obtain ⟨X,xsz,xin,xx⟩ := grow a ha
  obtain ⟨Y,ysz,yin,yy⟩ := grow b hb
  obtain ⟨Z,zsz,zin,zz⟩ := grow c hc
  by_contra! ruled
  have no {a b} {M N : Finset (Fin 65)} (ha : a∈T) (hb : b∈T) (diff : a≠b)
      (subset : M⊆(A.sides i).toFinset)
      (f : ∀ z∈M,z≠x ∧ colour z a=blue) (g : ∀ z∈N,z≠x ∧ colour z b=blue) : Disjoint M N := by
    apply Finset.disjoint_left.mpr
    intro z zm zn
    exact ruled z (List.mem_toFinset.mp (subset zm)) (f _ zm).1
      a (edges _ ha).1 b (edges _ hb).1 diff (edges _ ha).2 (f _ zm).2 (edges _ hb).2 (g _ zn).2
  have xy := no ha hb ab xin xx yy
  have xz := no ha hc ca.symm xin xx zz
  have yz := no hb hc cb.symm yin yy zz
  have enough := (Finset.card_le_card (Finset.union_subset (Finset.union_subset xin yin) zin)).trans
    (size_le A D i)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    Finset.card_union_of_disjoint xy] at enough
  omega

theorem chain4 {w x y z v : Fin 65}
    (xy : colour x y=blue) (yz : colour y z=blue) (zv : colour z v=blue)
    (vw : colour v w=blue) (nodup : [x,y,z,v,w].Nodup) :
    Nonempty (Route (fun i j=>colour i j=blue) [x,y,z,v,w] 4 x w) := by
  let tail : Route (fun i j=>colour i j=blue) [w] 0 w w := {
    path:={ vertex:=fun _=>w,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega), step:=by intro i;have := i.isLt; omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  simp only [List.nodup_cons] at nodup
  exact ⟨((((tail.prepend v nodup.2.2.2.1 vw).prepend z nodup.2.2.1 zv).prepend y
    nodup.2.1 yz).prepend x nodup.1 xy)⟩

theorem four (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i x) (hx : x∈A.sides i) (w) (outside : w∉pool A.sides)
    (many : Supply colour blue w (A.sides (!i)) 17) :
    Nonempty (Route (fun i j=>colour i j=blue) (w::pool A.sides) 4 w x) := by
  obtain ⟨u,hu,ne,a,ha,b,hb,diff,xa,ua,xb,ub⟩ := square A D stock i x hx
  obtain ⟨F,fs,f⟩ := stock i u hu
  obtain ⟨W,ws,g⟩ := many
  have cap : (F∪W).card≤28 := (Finset.card_le_card (show F∪W ⊆ (A.sides (!i)).toFinset by
    intro z hz
    apply List.mem_toFinset.mpr
    exact (Finset.mem_union.mp hz).elim (fun h=>(f _ h).1) (fun h=>(g _ h).1))).trans (size_le A D _)
  have eq := Finset.card_union_add_card_inter F W
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<(F∩W).card)
  obtain ⟨vin,uv⟩ := f v (Finset.mem_inter.mp hv).1
  have wv := (g v (Finset.mem_inter.mp hv).2).2
  obtain ⟨z,zin,vz,uz,xz⟩ : ∃ z∈A.sides (!i),v≠z ∧ colour u z=blue ∧ colour x z=blue := by
    by_cases e : v=a
    · exact ⟨b,hb,e.symm ▸ diff,ub,xb⟩
    exact ⟨a,ha,e,ua,xa⟩
  have apart (x) (hx : x∈pool A.sides) : w≠x := fun e=>outside (e.symm ▸ hx)
  have nd : [w,v,u,z,x].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    exact ⟨⟨apart _ (mem A vin),apart _ (mem A hu),apart _ (mem A zin),apart _ (mem A hx)⟩,
      ⟨(A.apart i _ hu _ vin).symm,vz,(A.apart i _ hx _ vin).symm⟩,
      ⟨A.apart i _ hu _ zin,ne⟩,⟨(A.apart i _ hx _ zin).symm,id⟩⟩
  obtain ⟨P⟩ := chain4 wv ((sym _ _).trans uv) uz ((sym _ _).trans xz) nd
  refine ⟨P.widen ?_⟩
  intro v' him
  simp only [List.mem_cons,List.not_mem_nil,or_false] at him
  rcases him with rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (mem A vin)
  · exact List.mem_cons_of_mem _ (mem A hu)
  · exact List.mem_cons_of_mem _ (mem A zin)
  exact List.mem_cons_of_mem _ (mem A hx)

theorem entrance (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i w) (outside : w∉pool A.sides) (many : Supply colour blue w (A.sides (!i)) 17)
    (j x) (hx : x∈A.sides j) (k : Nat) (low : 4≤k) (high : k≤15) (p : parity i j k) :
    Nonempty (Route (fun i j=>colour i j=blue) (w::pool A.sides) k w x) := by
  by_cases eq : k=4
  · subst k
    have same : i=j := by
      by_contra ne
      rw [parity,ite_eq_right ne] at p;omega
    subst j
    exact four A D stock i x hx w outside many
  obtain ⟨F,sz,f⟩ := many
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<F.card by omega)
  obtain ⟨v,hv,vx⟩ : ∃ v∈F,v≠x := by
    by_cases same : a=x
    · exact ⟨b,hb,same ▸ ab.symm⟩
    exact ⟨a,ha,same⟩
  have par : parity (!i) j (k-1) := by
    cases i <;> cases j <;> simp [parity] at * <;> omega
  obtain ⟨R⟩ := A.paths (!i) j v (f v hv).1 x hx vx (k-1) (by omega) (by omega) par
  have grown := R.prepend w outside (f v hv).2
  rw [show k-1+1=k by omega] at grown
  exact ⟨grown⟩

theorem backwards {x y : Fin 65} {L : List (Fin 65)} {k : Nat}
    (sym : ∀ x y,colour x y=colour y x)
    (P : Route (fun i j=>colour i j=blue) L k x y) :
    Nonempty (Route (fun i j=>colour i j=blue) L k y x) := by
  obtain ⟨Q,a,b,all⟩ := JoinAtPathEndpoint.reverse (fun x y e=>(sym y x).trans e) P.path
  refine ⟨⟨Q,a.trans P.ends,b.trans P.starts,?_⟩⟩
  intro i
  obtain ⟨j,e⟩:=all i
  rw [e]
  exact P.inside j

theorem extend (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (i w) (outside : w∉pool A.sides) (many : Supply colour blue w (A.sides (!i)) 17)
    (free : ∀ y∈A.sides i,colour w y≠blue) :
    ∃ B : Seed colour blue 4,Strong B ∧ A.order<B.order := by
  classical
  let L := fun j=> if j=i then w::A.sides j else A.sides j
  have kept (j) : A.sides j⊆L j := by
    intro y hy
    unfold L;split
    · exact List.mem_cons_of_mem _ hy
    exact hy
  have exactMem (j) (y) (hy : y∈L j) : (j=i ∧ y=w) ∨ y∈A.sides j := by
    by_cases same : j=i
    · simp only [L,ite_eq_left same,List.mem_cons] at hy
      exact hy.imp_left (fun e=>⟨same,e⟩)
    exact Or.inr (by simpa [L,same] using hy)
  have order : (pool L).Perm (w::pool A.sides) := by
    cases i
    · simp only [pool,L,Bool.true_eq_false,ite_true,ite_false,List.cons_append]
      exact List.Perm.refl _
    · simp [pool,L]
  have wide : w::pool A.sides⊆pool L := fun _ hx=>order.mem_iff.mpr hx
  have old : pool A.sides⊆pool L := fun _ hx=>wide (List.mem_cons_of_mem _ hx)
  have ind (j) (x) (hx : x∈L j) (y) (hy : y∈L j) (d : x≠y) : colour x y≠blue := by
    rcases exactMem j x hx with ⟨e,rfl⟩|x0
    · rcases exactMem j y hy with ⟨_,rfl⟩|y0
      · exact False.elim (d rfl)
      exact free _ (e ▸ y0)
    rcases exactMem j y hy with ⟨e,rfl⟩|y0
    · exact fun bad=>free x (e ▸ x0) ((sym _ x).trans bad)
    exact A.independent j x x0 y y0 d
  have paths : ExactPaths (fun x y=>colour x y=blue) L 4 15 := by
    intro j h x hx y hy diff k low high par
    rcases exactMem j x hx with ⟨rfl,rfl⟩|x0
    · rcases exactMem h y hy with ⟨_,rfl⟩|y0
      · exact False.elim (diff rfl)
      obtain ⟨P⟩ := entrance A D stock _ _ outside many h y y0 k low high par
      exact ⟨P.widen wide⟩
    rcases exactMem h y hy with ⟨rfl,rfl⟩|y0
    · have flip : parity h j k := by cases h <;> cases j <;> simpa [parity] using par
      obtain ⟨P⟩ := entrance A D stock _ _ outside many j x x0 k low high flip
      exact backwards sym (P.widen wide)
    obtain ⟨P⟩:=A.paths j h x x0 y y0 diff k low high par
    exact ⟨P.widen old⟩
  let B : Seed colour blue 4 := ⟨L,order.nodup_iff.mpr (List.nodup_cons.mpr ⟨outside,A.once⟩),ind,paths⟩
  refine ⟨B,?_,?_⟩
  · intro j x hx
    have fan : Supply colour blue x (A.sides (!j)) 12 := by
      rcases exactMem j x hx with ⟨e,rfl⟩|x0
      · subst j;obtain ⟨F,sz,f⟩:=many;exact ⟨F,by omega,f⟩
      exact stock _ _ x0
    obtain ⟨F,sz,f⟩:=fan
    exact ⟨F,sz,fun v hv=>⟨kept _ (f v hv).1,(f v hv).2⟩⟩
  change (pool A.sides).length<(pool L).length
  rw [order.length_eq,List.length_cons]
  omega

theorem extend_rich (A : Seed colour blue 4) (D : Data colour sym blue) (stock : Strong A)
    (w) (fresh : w∈A.rest) (rich : 16<(colourGraph colour sym blue).degreeIn (pool A.sides) w) :
    ∃ B : Seed colour blue 4,Strong B ∧ A.order<B.order := by
  classical
  let G := colourGraph colour sym blue
  let F := ((pool A.sides).filter (fun x=>decide (G.Adj w x))).toFinset
  have size : 17≤F.card := by
    rw [show F.card=_ from List.toFinset_card_of_nodup (A.once.filter (fun x=>decide (G.Adj w x)))]
    rw [←List.countP_eq_length_filter]
    exact rich
  have hits (x) (hx : x∈F) : x∈pool A.sides ∧ colour w x=blue := by
    have e := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact ⟨e.1,(of_decide_eq_true e.2).2⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<F.card)
  obtain ⟨i,hi⟩ : ∃ i,z∈A.sides i := by
    rcases List.mem_append.mp (hits z hz).1 with l|r
    · exact ⟨false,l⟩
    exact ⟨true,r⟩
  have no (x) (hx : x∈A.sides (!i)) : colour w x≠blue :=
    BipartiteLayerCleaning.no_opposite_touches (m:=8) (by decide) A.sides A.apart
      colour sym blue A.paths (by decide) (by decide) D.absent w (A.off w fresh)
      i z hi x hx (hits _ hz).2
  apply extend A D stock (!i) w (A.off w fresh) _ no
  rw [Bool.not_not]
  refine ⟨F,size,?_⟩
  intro x hx
  obtain ⟨atX,hit⟩:=hits x hx
  have cannot : x∉A.sides (!i) := fun mem=>no _ mem hit
  refine ⟨?_,hit⟩
  cases i
  · exact (List.mem_append.mp atX).resolve_right cannot
  exact (List.mem_append.mp atX).resolve_left cannot

theorem excludes (A : Seed colour blue 4) (D : Data colour sym blue)
    (stock : Strong A) (large : 33≤A.order) : False := by
  classical
  let P (n : Nat) := ∃ B : Seed colour blue 4,Strong B ∧ B.order=n
  let m:=Nat.findGreatest P 50
  obtain ⟨B,ready,size⟩ := Nat.findGreatest_spec (P:=P) (m:=A.order) (n:=50)
    (A.upper D (by decide)) ⟨A,stock,rfl⟩
  change B.order=m at size
  have best (C : Seed colour blue 4) (valid : Strong C) : C.order≤m :=
    Nat.le_findGreatest (P:=P) (C.upper D (by decide)) ⟨C,valid,rfl⟩
  have low:=best A stock
  apply C17DoubleLayer.impossible B D (by omega)
  intro w hw
  by_contra! high
  obtain ⟨C,ok,more⟩:=extend_rich B D ready _ hw high
  have own:=best C ok
  omega

#print axioms excludes
end Erdos556External.C17StrongSeed

namespace Erdos556External.C17Seeds
open Erdos556 LayerRoutes BipartiteLayerTransport OddBipRectangles
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {N d p : Nat} {R : Fin N → Fin N → Prop} {x y : Fin N}
    {sides : Bool → List (Fin N)}

theorem reverse (H : System R sides d) (P : Route R (pool sides) p x y) :
    Nonempty (Route R (pool sides) p y x) := by
  obtain ⟨Q,a,b,all⟩ := JoinAtPathEndpoint.reverse H.sym P.path
  refine ⟨⟨Q,a.trans P.ends,b.trans P.starts,?_⟩⟩
  intro i
  obtain ⟨j,e⟩:=all i
  rw [e]
  exact P.inside j

private theorem pick (H : System R sides d) (stock : 12≤d) {i}
    (hx : x∈sides i) (y : Fin N) : ∃ v∈sides (!i),R x v ∧ v≠y := by
  have large := H.degree _ _ hx
  obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(neighbours R x (sides (!i))).card)
  obtain ⟨v,hv,vy⟩ : ∃ v∈neighbours R x (sides (!i)),v≠y := by
    by_cases e : a=y
    · exact ⟨b,hb,e ▸ diff.symm⟩
    exact ⟨a,ha,e⟩
  exact ⟨v,List.mem_toFinset.mp (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2,vy⟩

theorem common (H : System R sides d) {i} (hx : x∈sides i) (hy : y∈sides i)
    (avoid : Finset (Fin N)) (small : (sides (!i)).length+avoid.card<2*d) :
    ∃ z∈sides (!i), R x z ∧ R y z ∧ z∉avoid := by
  let A:=neighbours R x (sides (!i))
  let B:=neighbours R y (sides (!i))
  have cap : (A∪B).card≤(sides (!i)).length :=
    (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans (List.toFinset_card_le _)
  have many : d≤A.card := H.degree _ _ hx
  have more : d≤B.card := H.degree _ _ hy
  have bound := Finset.card_union_add_card_inter A B
  by_contra! no
  have bad : A∩B⊆avoid := by
    intro z hz
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
    exact no z (List.mem_toFinset.mp (Finset.mem_filter.mp a).1) (Finset.mem_filter.mp a).2
      (Finset.mem_filter.mp b).2
  have := Finset.card_le_card bad
  omega

private theorem route3 {a b : Fin N} (distinct : [x,a,b,y].Nodup)
    (xa : R x a) (ab : R a b) (by' : R b y)
    (inside : [x,a,b,y]⊆pool sides) : Nonempty (Route R (pool sides) 3 x y) := by
  let tail : Route R [y] 0 y y := {
    path:={ vertex:=fun _=>y,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega)
            step:=by intro i;have := i.isLt;omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  simp only [List.nodup_cons] at distinct
  exact ⟨(((tail.prepend b distinct.2.2.1 by').prepend a distinct.2.1 ab).prepend x
    distinct.1 xa).widen inside⟩

theorem three (H : System R sides d) (stock : 12≤d) {i}
    (hx : x∈sides i) (hy : y∈sides (!i)) (small : (sides i).length+1<2*d) :
    Nonempty (Route R (pool sides) 3 x y) := by
  obtain ⟨v,hv,xv,vy⟩ := pick H stock hx y
  obtain ⟨z,hz,vz,yz,zx⟩ := common H hv hy {x} (by simpa)
  rw [Bool.not_not] at hz
  have ne : x≠z := fun e=>zx (Finset.mem_singleton.mpr e.symm)
  refine route3 ?_ xv vz (H.sym _ _ yz) ?_
  · simp [List.nodup_cons,List.not_mem_nil,H.apart _ _ hx _ hv,ne,H.apart _ _ hx _ hy,
      (H.apart _ _ hz _ hv).symm,vy,H.apart _ _ hz _ hy]
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact mem hx
  · exact mem hv
  · exact mem hz
  exact mem hy

private theorem connect {i} (H : System R sides d) {z u v}
    (hx : x∈sides i) (hy : y∈sides i) (hz : z∈sides i)
    (hu : u∈sides (!i)) (hv : v∈sides (!i)) (xy : x≠y) (zx : z≠x) (zy : z≠y)
    (uv : u≠v) (xu : R x u) (zu : R z u) (zv : R z v) (yv : R y v) :
    Nonempty (Route R (pool sides) 4 x y) := by
  let tail : Route R [y] 0 y y := {
    path:={ vertex:=fun _=>y,injective:=fun i j _=>Fin.ext (by have := i.isLt;have := j.isLt;omega)
            step:=by intro i;have := i.isLt;omega }
    starts:=rfl,ends:=rfl,inside:=fun _=>List.mem_singleton_self _ }
  have nd : [x,u,z,v,y].Nodup := by
    simp [List.nodup_cons,H.apart _ _ hx _ hu,zx.symm,H.apart _ _ hx _ hv,xy,
      (H.apart _ _ hz _ hu).symm,uv,(H.apart _ _ hy _ hu).symm,H.apart _ _ hz _ hv,
      zy,(H.apart _ _ hy _ hv).symm]
  simp only [List.nodup_cons] at nd
  let P:=(((tail.prepend v nd.2.2.2.1 (H.sym _ _ yv)).prepend z nd.2.2.1 zv).prepend u
    nd.2.1 (H.sym _ _ zu)).prepend x nd.1 xu
  refine ⟨P.widen ?_⟩
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact mem hx
  · exact mem hu
  · exact mem hz
  · exact mem hv
  exact mem hy

theorem four (H : System R sides d) (stock : 12≤d) {i}
    (hx : x∈sides i) (hy : y∈sides i) (xy : x≠y)
    (total : (pool sides).length+3≤4*d) (cap : (sides i).length≤28) :
    Nonempty (Route R (pool sides) 4 x y) := by
  by_cases small : (sides i).length+2<2*d
  · obtain ⟨u,hu,xu,_⟩ := pick H stock hx y
    obtain ⟨v,hv,yv,vu⟩ := pick H stock hy u
    obtain ⟨z,hz,uz,vz,off⟩ := common H hu hv {x,y} (by simpa [xy])
    rw [Bool.not_not] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
    exact connect H hx hy hz hu hv xy off.1 off.2 vu.symm xu (H.sym _ _ uz) (H.sym _ _ vz) yv
  have other : (sides (!i)).length<2*d := by
    have eq : (sides i).length+(sides (!i)).length=(pool sides).length := by
      cases i<;>simp [pool,Nat.add_comm]
    omega
  let T := neighbours R x (sides (!i))
  have big : 12≤T.card := stock.trans (H.degree _ _ hx)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  obtain ⟨c,hc0⟩ := Finset.card_pos.mp (show 0<((T.erase a).erase b).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega)
  obtain ⟨cb,hc1⟩:=Finset.mem_erase.mp hc0
  obtain ⟨ca,hc⟩:=Finset.mem_erase.mp hc1
  have old (a) (ha : a∈T) : a∈sides (!i) := List.mem_toFinset.mp (Finset.mem_filter.mp ha).1
  let row := fun a=>neighbours R a (sides i) \ {x,y}
  have large (a) (ha : a∈T) : 10≤(row a).card := by
    have many := H.degree _ _ (old a ha)
    rw [Bool.not_not] at many
    have sub := Finset.card_sdiff_add_card_inter (neighbours R a (sides i)) {x,y}
    have bound : ((neighbours R a (sides i))∩{x,y}).card≤2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp [xy])
    unfold row
    omega
  by_contra stuck
  have sep (a b) (ha : a∈T) (hb : b∈T) (diff : a≠b) : Disjoint (row a) (row b) := by
    apply Finset.disjoint_left.mpr
    intro z first second
    obtain ⟨z1,off⟩:=Finset.mem_sdiff.mp first
    obtain ⟨z2,_⟩:=Finset.mem_sdiff.mp second
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
    have hz := List.mem_toFinset.mp (Finset.mem_filter.mp z1).1
    obtain ⟨v,hv,zv,yv,_⟩:=common H hz hy ∅ (by simpa)
    refine stuck ?_
    by_cases d : a=v
    · exact connect H hx hy hz (old _ hb) hv xy off.1 off.2 (d ▸ diff.symm)
        (Finset.mem_filter.mp hb).2 (H.sym _ _ (Finset.mem_filter.mp z2).2) zv yv
    exact connect H hx hy hz (old _ ha) hv xy off.1 off.2 d (Finset.mem_filter.mp ha).2
      (H.sym _ _ (Finset.mem_filter.mp z1).2) zv yv
  have sub (a) : row a⊆(sides i).toFinset :=
    fun z hz=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
  have bound := (Finset.card_le_card (Finset.union_subset (Finset.union_subset (sub a) (sub b)) (sub c))).trans
    ((List.toFinset_card_le _).trans cap)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨sep a c ha hc ca.symm,sep b c hb hc cb.symm⟩),
    Finset.card_union_of_disjoint (sep a b ha hb ab)] at bound
  have l:=large a ha
  have m:=large b hb
  have n:=large c hc
  omega

theorem numerical : ∀ d : Fin 16,∀ p : Fin 14,12≤d.val → 3≤p.val →
    (if d.val≤13 then 150 else 240) ≤
      (p.val+1)/2*((d.val-(p.val+2)/2)*(d.val-(p.val+2)/2)) := by decide +kernel

theorem exact_paths (H : System R sides d) (stock : 12≤d) (upper : d≤15)
    (total : (pool sides).length+3≤4*d)
    (cap : ∀ i,(sides i).length≤28)
    (budget : ∀ i,(missing R sides i).card < (if d≤13 then 150 else 240)) :
    ExactPaths R sides 4 15 := by
  intro i j x hx y hy neq k low high par
  have base : ∀ k,3≤k → k≤15 → parity i j k → Nonempty (Route R (pool sides) k x y) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro lo hi demand
      by_cases early : t≤4
      · by_cases e : i=j
        · subst j
          have eq : t=4 := by rw [parity,ite_eq_left rfl] at demand;omega
          subst t
          exact four H stock hx hy neq total (cap i)
        have eq : t=3 := by rw [parity,ite_eq_right e] at demand;omega
        subst t
        have flip : j= !i := by cases i <;> cases j <;> simp_all
        subst j
        by_cases small : (sides i).length+1<2*d
        · exact three H stock hx hy small
        have sum : (sides i).length+(sides (!i)).length=(pool sides).length := by
          cases i <;>simp [pool,Nat.add_comm]
        obtain ⟨P⟩ := three H stock hy (show x∈sides (!(!i)) by simpa) (by omega)
        exact reverse H P
      have prev : parity i j (t-2) := by
        unfold parity at *
        omega
      obtain ⟨P⟩ := ih (t-2) (by omega) (by omega) (by omega) prev
      by_contra none
      have blocked : ¬Nonempty (Route R (pool sides) (t-2+2) x y) := by
        rwa [show t-2+2=t by omega]
      have areaBound := area H P hx blocked
      have numbers : (if d≤13 then 150 else 240) ≤
          (t-2+1)/2*((d-(t-2+2)/2)*(d-(t-2+2)/2)) :=
        numerical ⟨d,by omega⟩ ⟨t-2,by omega⟩ stock (show 3≤t-2 by omega)
      exact Nat.not_lt_of_ge (numbers.trans areaBound) (budget i)
  exact base k (by omega) high par

#print axioms exact_paths
end Erdos556External.C17Seeds

namespace Erdos556External.C17BipCore
open Erdos556 RamseyC9 C17DoubleLayer C17StrongSeed OddBipRectangles BipartiteLayerTransport
open ActualInitialPaths (sides mem_sides sides_distinct sides_length sides_cover sides_apart)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {colour : Erdos556.EdgeColouring 65} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {xs : List (Fin 65)} {part : {v : Fin 65 // v∈xs}→Bool}

theorem ordered (nd : xs.Nodup) (part : {v : Fin 65 // v∈xs}→Bool)
    (i : Bool) : ((sides xs part i)++(sides xs part (!i))).Perm xs := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
    ⟨sides_distinct _ nd _ _,sides_distinct _ nd _ _,sides_apart _ _ _⟩) nd).mpr
  intro x
  rw [List.mem_append,mem_sides,mem_sides]
  constructor
  · exact fun h=>h.elim (fun e=>e.choose) (fun e=>e.choose)
  intro hx
  by_cases same : part ⟨x,hx⟩=i
  · exact Or.inl ⟨hx,same⟩
  right
  exact ⟨hx,by cases i<;>cases h : part ⟨x,hx⟩<;>simp_all⟩

theorem row (sym : ∀ x y,colour x y=colour y x) (L : List (Fin 65)) (nd : L.Nodup)
    (x : Fin 65) (off : ∀ y∈L,x≠y) :
    (colourGraph colour sym blue).degreeIn L x=(OddBipRectangles.neighbours (fun x y=>colour x y=blue) x L).card := by
  classical
  rw [Graph.degreeIn,List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext y
  simp only [OddBipRectangles.neighbours,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
    Finset.mem_filter]
  exact ⟨fun e=>⟨e.1,e.2.2⟩,fun e=>⟨e.1,off y e.1,e.2⟩⟩

private theorem count {N : Nat} (R : Fin N→Fin N→Prop) (A : Bool→List (Fin N)) (i : Bool) :
    (∑ x∈(A (!i)).toFinset,(OddBipRectangles.neighbours R x (A i)).card)+
      (missing R A i).card=(A (!i)).toFinset.card*(A i).toFinset.card := by
  classical
  let F:=(A (!i)).toFinset ×ˢ (A i).toFinset
  let present:=fun e : Fin N × Fin N=>R e.1 e.2
  have marked : (F.filter present).card=∑ x∈(A (!i)).toFinset,
      (OddBipRectangles.neighbours R x (A i)).card := by
    calc
      _ = ∑ e ∈ F,if present e then 1 else 0 := by rw [←Finset.sum_filter];simp
      _ = _ := by
        unfold F;rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro x _
        unfold OddBipRectangles.neighbours present
        rw [←Finset.sum_filter]
        simp
  have total:=Finset.card_filter_add_card_filter_not (s:=F) present
  rw [marked] at total
  exact total.trans (Finset.card_product _ _)

private theorem neighbour_info {N : Nat} {R : Fin N→Fin N→Prop} {x y} {A : List (Fin N)}
    (h : y∈OddBipRectangles.neighbours R x A) : y∈A ∧ R x y :=
  ⟨List.mem_toFinset.mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

theorem defect (sym : ∀ x y,colour x y=colour y x) (nd : xs.Nodup)
    (part : {v : Fin 65 // v∈xs}→Bool)
    (stable : ∀ i,∀ x∈sides xs part i,∀ y∈sides xs part i,x≠y→colour x y≠blue) (i : Bool) :
    (colourGraph colour sym blue).edgeCountIn xs+
    (missing (fun x y=>colour x y=blue) (sides xs part) i).card ≤ xs.length*xs.length/4 := by
  classical
  let G:=colourGraph colour sym blue
  let A:=sides xs part
  let R:=fun x y=>colour x y=blue
  have marked : (∑ x∈(A (!i)).toFinset,(OddBipRectangles.neighbours R x (A i)).card)=
      ((A (!i)).map (G.degreeIn (A i))).sum := by
    rw [←List.sum_toFinset _ (sides_distinct _ nd _ _)]
    exact Finset.sum_congr rfl (fun x hx=>(row sym _ (sides_distinct _ nd _ _) x
      (fun y hy=>(sides_apart _ _ i y hy x (List.mem_toFinset.mp hx)).symm)).symm)
  have partition : (A (!i)++A i).Perm xs := List.perm_append_comm.trans (ordered nd part i)
  have split := G.edgeCountIn_perm partition
  have zero j : G.edgeCountIn (A j)=0 := CutEdgeBudget.independent_edges_zero _ _
    (fun x hx y hy hit=>stable j x hx y hy hit.1 hit.2)
  rw [G.edgeCountIn_append,zero,zero,Nat.zero_add,←marked] at split
  have sizes:=partition.length_eq
  rw [List.length_append] at sizes
  have cap:=BalancedCutProduct.product_cap (A (!i)).length (A i).length
  rw [sizes] at cap
  have total:=count R A i
  rw [split,List.toFinset_card_of_nodup (sides_distinct _ nd _ _),
      List.toFinset_card_of_nodup (sides_distinct _ nd _ _)] at total
  exact total.trans_le cap

theorem excluded (D : Data colour sym blue) (nd : xs.Nodup)
    (part : {v : Fin 65 // v∈xs}→Bool)
    (proper : ∀ x y : {v : Fin 65 // v∈xs}, (colourGraph colour sym blue).Adj x.val y.val→part x≠part y)
    (d : Nat) (lo : 12≤d) (hi : d≤15) (size : 33≤xs.length)
    (order : xs.length+3≤4*d) (minimum : ∀ x∈xs,d≤(colourGraph colour sym blue).degreeIn xs x)
    (dense : xs.length*xs.length/4<(colourGraph colour sym blue).edgeCountIn xs+
      (if d≤13 then 150 else 240)) : False := by
  classical
  let G:=colourGraph colour sym blue
  let A:=sides xs part
  let R:=fun x y=>colour x y=blue
  have stable (i) (x) (hx : x∈A i) (y) (hy : y∈A i) (diff : x≠y) : ¬R x y := by
    obtain ⟨xold,xi⟩:= (mem_sides _ _ _ _).mp hx
    obtain ⟨yold,yi⟩:= (mem_sides _ _ _ _).mp hy
    exact fun e=>proper ⟨x,xold⟩ ⟨y,yold⟩ ⟨diff,e⟩ (xi.trans yi.symm)
  have cap (i) : (A i).length≤28 := D.stable _ (sides_distinct _ nd _ i) (stable i)
  have deg (i) (x) (hx : x∈A i) : d≤(OddBipRectangles.neighbours R x (A (!i))).card := by
    obtain ⟨xold,_⟩:= (mem_sides _ _ _ _).mp hx
    have bound:=minimum x xold
    have rewrite : G.degreeIn xs x=G.degreeIn (A i) x+G.degreeIn (A (!i)) x := by
      unfold Graph.degreeIn
      rw [←List.countP_append]
      exact (ordered nd part i).symm.countP_eq _
    have zero : G.degreeIn (A i) x=0 := List.countP_eq_zero.mpr (fun y hy h=>
      stable i x hx y hy (of_decide_eq_true h).1 (of_decide_eq_true h).2)
    rw [rewrite,zero,Nat.zero_add,row sym _ (sides_distinct _ nd _ _) x (sides_apart _ _ _ _ hx)] at bound
    exact bound
  let H : OddBipRectangles.System R A d :=
    ⟨fun x y h=>(sym y x).trans h,sides_apart _ _,stable,deg⟩
  have order' : (pool A).length+3≤4*d := by rw [sides_length];exact order
  have budget (i) : (missing R A i).card<(if d≤13 then 150 else 240) := by
    have cap' : G.edgeCountIn xs+(missing R A i).card≤xs.length*xs.length/4 :=
      defect sym nd part stable i
    unfold G at cap'
    omega
  let seed : Seed colour blue 4 := ⟨A,List.nodup_append.mpr
    ⟨sides_distinct _ nd _ _,sides_distinct _ nd _ _,sides_apart _ _ _⟩,
    stable,C17Seeds.exact_paths H lo hi order' cap budget⟩
  have strong : Strong seed := by
    intro i x hx
    refine ⟨_,lo.trans (deg i x hx),?_⟩
    intro y hy
    exact neighbour_info hy
  exact C17StrongSeed.excludes seed D strong (size.trans_eq (sides_length _ _).symm)

#print axioms excluded
end Erdos556External.C17BipCore

/-! Least-order dense subgraph of the selected C17 colour. -/
namespace Erdos556External.C17DenseCore
open Erdos556 RamseyC9 SimpleGraph C17DoubleLayer ActualSeparatorBudget
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 20000

def floor (s : Nat) :=
  if s≤36 then 12 else if s≤49 then 13 else if s≤53 then 14 else if s≤56 then 15
  else if s≤61 then 16 else 17

def links (_s : Nat) := 8

def cap (s : Nat) :=
  if s≤32 then AdaptiveCutCaps.cap 8 0 s
  else if s≤36 then 256+11*(s-32)
  else if s≤49 then 300+12*(s-36)
  else if s≤53 then 456+13*(s-49)
  else if s≤56 then 508+14*(s-53)
  else if s≤61 then 550+15*(s-56)
  else 625+16*(s-61)

private theorem recurrence {s : Nat} (young : 33≤s) (upper : s≤65) :
    cap s=cap (s-1)+(floor s-1) := by
  have rows : ∀ j : Fin 66,33≤j.val → cap j.val=cap (j.val-1)+(floor j.val-1) := by
    decide +kernel
  exact rows ⟨s,by omega⟩ young

structure Core (G : Graph 65) where
  vertices : List (Fin 65)
  once : vertices.Nodup
  lower : 33≤vertices.length
  upper : vertices.length≤65
  proper : ∀ xs : List (Fin 65),xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤cap xs.length
  dense : cap vertices.length<G.edgeCountIn vertices
  minimum : ∀ v∈vertices,floor vertices.length≤G.degreeIn vertices v

variable {colour : Erdos556.EdgeColouring 65} {sym : ∀ x y,colour x y=colour y x} {blue : Fin 3}
  {G : Graph 65}

theorem recruit (lim : C17Front.Limit) (colour : Erdos556.EdgeColouring 65) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 17 colour) :
    ∃ blue,Nonempty (Data colour sym blue) ∧ Nonempty (Core (colourGraph colour sym blue)) := by
  classical
  obtain ⟨c,dense,T,big,two,nonbip⟩:=C17Front.select lim colour sym absent
  let H:=colourGraph colour sym c
  let D : Data colour sym c := {
    absent:=absent
    stable:=C17Front.stable colour sym c absent
    dense:=dense
    n:=T.order
    large:=big
    B:=H.induced T.vertex
    two:=two
    nonbip:=nonbip
    embed:=⟨T.vertex,T.injective⟩
    subgraph:=fun _ _ e=>e.2 }
  let P (s : Nat) := ∃ L : List (Fin 65),L.Nodup ∧ L.length=s ∧ cap s<H.edgeCountIn L
  have good : ∃ s,P s := by
    refine ⟨65,List.finRange 65,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [Graph.edgeCountIn_finRange]
    exact Nat.lt_of_lt_of_le (by decide +kernel : cap 65<690) dense
  obtain ⟨L,distinct,len,dense⟩:=Nat.find_spec good
  rw [←len] at dense
  have proper (xs : List (Fin 65)) (nd : xs.Nodup) (less : xs.length<L.length) :
      H.edgeCountIn xs≤cap xs.length := by
    by_contra! excess
    exact Nat.find_min good (show xs.length<Nat.find good by omega) ⟨xs,nd,rfl,excess⟩
  have low : 33≤L.length := by
    by_contra! small
    rw [cap,ite_eq_left (show L.length≤32 by omega)] at dense
    exact Nat.not_lt_of_ge (AdaptiveCutCaps.actual_small_cap (m:=8) (C:=0) (by decide)
      colour sym c absent L distinct (by omega)) dense
  have high : L.length≤65 := by
    have := distinct.length_le_of_subset
      (show L⊆List.finRange 65 from fun _ _=>List.mem_finRange _)
    simpa using this
  have stock (x) (mem : x∈L) : floor L.length≤H.degreeIn L x := by
    have sz : (L.erase x).length=L.length-1 := List.length_erase_of_mem mem
    have bound:=proper (L.erase x) (distinct.erase x) (by omega)
    rw [sz] at bound
    have split:=H.edgeCountIn_erase mem
    have add:=recurrence low high
    omega
  exact ⟨c,⟨D⟩,⟨⟨L,distinct,low,high,proper,dense,stock⟩⟩⟩

theorem nonbip (D : Data colour sym blue) (K : Core (colourGraph colour sym blue))
    (part : {v : Fin 65 // v∈K.vertices}→Bool)
    (proper : ∀ x y : {v : Fin 65 // v∈K.vertices},
      (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) : False := by
  let s:=K.vertices.length
  have low : 33≤s:=K.lower
  have high : s≤65:=K.upper
  have small : s≤56 := by
    let A := ActualInitialPaths.sides K.vertices part
    have side (i : Bool) : (A i).length≤28 := by
      apply D.stable _ (ActualInitialPaths.sides_distinct _ K.once _ _)
      intro x hx y hy diff edge
      obtain ⟨a,left⟩:=(ActualInitialPaths.mem_sides _ _ _ _).mp hx
      obtain ⟨b,right⟩:=(ActualInitialPaths.mem_sides _ _ _ _).mp hy
      exact proper ⟨x,a⟩ ⟨y,b⟩ ⟨diff,edge⟩ (left.trans right.symm)
    have sizes : (A false).length+(A true).length=s := by
      rw [←List.length_append]
      exact ActualInitialPaths.sides_length _ _
    have left:=side false
    have right:=side true
    omega
  have bound : 12≤floor s ∧ floor s≤15 ∧ s+3≤4*floor s ∧
      s*s/4<cap s+1+(if floor s≤13 then 150 else 240) := by
    have rows : ∀ j : Fin 57,33≤j.val → 12≤floor j.val ∧ floor j.val≤15 ∧
        j.val+3≤4*floor j.val ∧ j.val*j.val/4<cap j.val+1+(if floor j.val≤13 then 150 else 240) :=
      by decide +kernel
    exact rows ⟨s,by omega⟩ low
  have density : cap s+1≤(colourGraph colour sym blue).edgeCountIn K.vertices := K.dense
  exact C17BipCore.excluded D K.once part proper (floor s) bound.1 bound.2.1 (by have := K.lower;omega)
    bound.2.2.1 K.minimum (bound.2.2.2.trans_le (Nat.add_le_add_right density _))

def cost (s t a : Nat) :=
  let b:=s-t-a
  min (cap (a+t)+cap (t+b)) (min (cap a+a*t+cap (t+b)) (cap b+b*t+cap (a+t)))

private theorem cuts : ∀ r : Fin 33,∀ k : Fin 8,∀ h : Fin 66,
    let s:=r.val+33
    let t:=k.val
    let a:=h.val
    t<links s → a+t<s → floor s+1≤a+t → floor s+1≤s-a → cost s t a≤cap s :=
  by decide +kernel

private theorem raw (G : Graph 65) (host A S B : List (Fin 65))
    (shape : (A++S++B).Perm host) (none : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    G.edgeCountIn host≤G.edgeCountIn A+A.length*S.length+G.edgeCountIn (S++B) := by
  have eq := G.edgeCountIn_perm shape
  rw [List.append_assoc,G.edgeCountIn_append] at eq
  have rows := CutEdgeBudget.row_sum_le A (G.degreeIn (S++B)) S.length (by
    intro x hx
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (none x hx),Nat.add_zero]
    exact List.countP_le_length)
  omega

theorem connectivity (K : Core G) :
    ∀ D : Set {v : Fin 65 // v∈K.vertices}, D.ncard<links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph G).induce {v|v∈K.vertices}).induce Dᶜ).Connected := by
  have low:=K.lower
  have high:=K.upper
  have width : links K.vertices.length≤8 := by unfold links;omega
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily (InitialCoreConnectivity.actualGraph G)
    K.vertices K.once (by omega)
  intro S A B few part first last cross
  have none : ∀ x∈A,∀ y∈B,¬G.Adj x y:=cross
  have swapped : (B++S++A).Perm K.vertices := by
    have s1 : (B++S++A).Perm (A++(B++S)):=List.perm_append_comm
    have s2 : (B++S).Perm (S++B):=List.perm_append_comm
    exact (show (B++S++A).Perm (A++S++B) by
      simpa only [List.append_assoc] using s1.trans (s2.append_left A)).trans part
  have reverse (y) (hy : y∈B) (x) (hx : x∈A) (e : G.Adj y x) : False :=
    none x hx y hy (G.symmetric e)
  obtain ⟨x,hx⟩:=List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B last
  have xIn := part.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have yIn := part.subset (List.mem_append_right _ hy)
  have left := side_order_of_actual_degree G _ _ _ _ part none x hx (K.minimum x xIn)
  have right := side_order_of_actual_degree G _ _ _ _ swapped reverse y hy (K.minimum y yIn)
  have size:=part.length_eq
  simp only [List.length_append] at size
  have posa:=List.length_pos_of_mem hx
  have posb:=List.length_pos_of_mem hy
  have split : B.length=K.vertices.length-S.length-A.length := by omega
  have checked : cost K.vertices.length S.length A.length≤cap K.vertices.length := by
    have e := cuts ⟨K.vertices.length-33,by omega⟩ ⟨S.length,by omega⟩ ⟨A.length,by omega⟩
    simp only [show K.vertices.length-33+33=K.vertices.length by omega] at e
    exact e few (by omega) left (by omega)
  have bound := K.proper
  have nd:=part.nodup_iff.mpr K.once
  have nleft:=(List.nodup_append.mp nd).1
  have nright:=(List.nodup_append.mp (swapped.nodup_iff.mpr K.once)).1
  have leftCap:=bound (A++S) nleft (by rw [List.length_append];omega)
  have rightCap:=bound (S++B) (List.perm_append_comm.nodup_iff.mp nright) (by rw [List.length_append];omega)
  have rightCap':=bound (B++S) nright (by rw [List.length_append];omega)
  have leftCap':=bound (S++A) (List.perm_append_comm.nodup_iff.mp nleft) (by rw [List.length_append];omega)
  have aCap:=bound A (List.nodup_append.mp nleft).1 (by omega)
  have bCap:=bound B (List.nodup_append.mp nright).1 (by omega)
  simp only [List.length_append] at leftCap rightCap leftCap' rightCap'
  rw [Nat.add_comm S.length A.length] at leftCap'
  have direct := host_edge_budget G _ _ _ _ part none
  have forward := raw G _ _ _ _ part none
  have backward := raw G _ _ _ _ swapped reverse
  have dense:=K.dense
  unfold cost at checked
  dsimp only at checked
  rw [←split] at checked
  omega

theorem frontier (lim : C17Front.Limit) (colour : Erdos556.EdgeColouring 65) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 17 colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬∃ part : {v : Fin 65 // v∈K.vertices}→Bool,∀ x y : {v : Fin 65 // v∈K.vertices},
        (colourGraph colour sym blue).Adj x.val y.val → part x≠part y) ∧
      ∀ D : Set {v : Fin 65 // v∈K.vertices}, D.ncard<links K.vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,⟨D⟩,⟨K⟩⟩:=recruit lim colour sym absent
  exact ⟨blue,K,fun ⟨part,proper⟩=>nonbip D K part proper,connectivity K⟩

#print axioms frontier
end Erdos556External.C17DenseCore

namespace Erdos556External.C17Triangle
open Erdos556 RamseyC9 C17DenseCore OddContactPath
open ActualOddBase ActualCoreComponents
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

variable {G : Graph 65} {c : Nat}

private theorem modest {c : Nat} (K : Core G) (tri : TriangleFree G K.vertices)
    (R : Rim G K.vertices c) (shape : c=13 ∨ c=15)
    (A : Finset (Fin 65)) (fresh : ∀ x∈A,Fresh R x)
    (degrees : ∀ x∈A, floor K.vertices.length≤weight R x+(A.filter (fun y=>G.Adj x y)).card)
    (young : K.vertices.length≤36) (size : A.card=K.vertices.length-c) :
    sum R A ≤ (if c=13 then A.card*5 else (A.card-5)*7) := by
  classical
  have low:=K.lower
  have stock : floor K.vertices.length=12:=by unfold floor;split_ifs <;> omega
  have high (x) (hx:x∈A) : weight R x≤c/2:=single R tri (fresh x hx).1
  have large (x) (hx:x∈A) (heavy : 6≤weight R x) (optimal : ∀ y∈A,weight R y≤weight R x) :
      sum R A ≤ (if c=13 then A.card*5 else (A.card-5)*7) := by
    let B:=A.filter (fun y=>G.Adj x y)
    have sub : B⊆A := Finset.filter_subset _ _
    have misses (y) (hy:y∈B) : weight R y≤c/2-weight R x := by
      have p:=pair R tri (fresh x hx) (fresh y (sub hy)) (Finset.mem_filter.mp hy).2
      omega
    have eq : sum R (A \ B)+sum R B=sum R A:=Finset.sum_sdiff sub
    have a:=sum_cap R misses
    have b:=sum_cap R (A:=A \ B) (h:=weight R x) (fun y hy=>optimal y (Finset.mem_sdiff.mp hy).1)
    rw [Finset.card_sdiff_of_subset sub] at b
    have card : floor K.vertices.length≤weight R x+B.card:=degrees x hx
    have top:=high x hx
    have room:=Finset.card_le_card sub
    rcases shape with rfl|rfl
    · rw [show weight R x=6 by omega] at a b
      rw [ite_eq_left rfl]
      omega
    rcases (show weight R x=6 ∨ weight R x=7 by omega) with e|e <;>
      rw [e] at a b <;> simp only [show ¬15=13 by decide,ite_false] <;> omega
  obtain ⟨x,hx,max⟩:=Finset.exists_max_image A (weight R) (Finset.card_pos.mp (by omega))
  by_cases enough : 6≤weight R x
  · exact large x hx enough max
  have cost:=sum_cap R (A:=A) (h:=5) (fun y hy=>by have := max y hy;omega)
  split <;>omega

private theorem simpleRows : ∀ s : Fin 37, 33≤s.val → ∀ c : Fin 16, c.val=13 ∨ c.val=15 →
    cap (s.val-c.val)+(c.val-1)*(c.val-1)/4+1+
      (if c.val=13 then (s.val-c.val)*5 else (s.val-c.val-5)*7)≤cap s.val := by decide +kernel

private theorem generalRows : ∀ s : Fin 66, 33≤s.val → ∀ c : Fin 16, 5≤c.val → c.val%2=1 →
    2*(c.val/4)+7≤floor s.val →
    cap (s.val-c.val)+((c.val-1)*(c.val-1)/4+1)+
      OddContactBound.cost c.val (floor s.val) (s.val-c.val)≤cap s.val := by decide +kernel

theorem excluded (K : Core G) (tri : TriangleFree G K.vertices)
    (R : Rim G K.vertices c) (lo : 5≤c) (odd : c%2=1) (hi : c≤15) : False := by
  have low:=K.lower
  have ceiling:=K.upper
  by_cases stock : 2*(c/4)+7≤floor K.vertices.length
  · have theoremBound:=OddContactStrong.bound cap K.once K.minimum K.proper tri R lo odd stock
    have priced:=generalRows ⟨K.vertices.length,by omega⟩ low ⟨c,by omega⟩ lo odd stock
    exact Nat.not_lt_of_ge (theoremBound.trans priced) K.dense
  have shape : c=13 ∨ c=15 := by unfold floor at stock;split_ifs at stock <;>omega
  have young : K.vertices.length≤36 := by unfold floor at stock;split_ifs at stock <;>omega
  classical
  let X:=(List.finRange c).map R.C
  let U:=K.vertices.filter (fun x=>decide (x∉X))
  have xnd : X.Nodup := (List.nodup_finRange _).map R.once
  have und : U.Nodup := K.once.filter _
  have ext (x : Fin 65) : x∈U ↔ x∈K.vertices ∧ x∉X := by simp [U]
  have inX (i : Fin c) : R.C i∈X := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have fresh (x) (mem : x∈U.toFinset) : Fresh R x := by
    obtain ⟨old,off⟩:=(ext x).mp (List.mem_toFinset.mp mem)
    exact ⟨old,fun i h=>off (h.symm ▸ inX i)⟩
  have part : (U++X).Perm K.vertices := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨und,xnd,fun x hx _ hy eq=>(ext x |>.mp hx).2 (eq.symm ▸ hy)⟩) K.once).mpr
    intro x
    rw [List.mem_append,ext]
    constructor
    · rintro (h|h)
      · exact h.1
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      exact R.inside _
    intro h
    by_cases here:x∈X
    · exact Or.inr here
    exact Or.inl ⟨h,here⟩
  have cyl : X.length=c := by simp [X]
  have order := part.length_eq
  rw [List.length_append,cyl] at order
  have card : U.toFinset.card=K.vertices.length-c := by
    rw [List.toFinset_card_of_nodup und];omega
  have rows (x : Fin 65) : G.degreeIn X x=weight R x := by
    rw [Graph.degreeIn,List.countP_map]
    unfold weight OddContactPath.rows
    rw [←List.toFinset_finRange]
    exact (List.nodup_finRange _).card_eq_countP.symm
  have degrees (x) (mem : x∈U.toFinset) :
      floor K.vertices.length≤weight R x+(U.toFinset.filter (fun y=>G.Adj x y)).card := by
    have large:=K.minimum x (fresh x mem).1
    have full : G.degreeIn K.vertices x=G.degreeIn (U++X) x:=part.symm.countP_eq _
    have eq : (U.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn U x:=und.card_eq_countP
    rw [full,Graph.degreeIn_append,rows] at large
    rw [eq,add_comm];exact large
  have charged:=modest K tri R shape U.toFinset fresh degrees young card
  rw [card] at charged
  have inner : G.edgeCountIn X≤(c-1)*(c-1)/4+1 :=
    OddContactStrong.inner tri R odd
  have cost : (U.map (G.degreeIn X)).sum=sum R U.toFinset := by
    rw [←List.sum_toFinset _ und]
    exact Finset.sum_congr rfl (fun x _=>rows x)
  have total:=G.edgeCountIn_perm part
  rw [G.edgeCountIn_append,cost] at total
  have cycle:=R.good
  have outside:=K.proper U und (by omega)
  rw [show U.length=K.vertices.length-c by omega] at outside
  have priced := simpleRows ⟨K.vertices.length,by omega⟩ K.lower ⟨c,by omega⟩ shape
  dsimp only at priced
  have high:=K.dense
  omega

theorem seed (K : Core G) (odd :
    ¬∃ part : {v : Fin 65 // v∈K.vertices}→Bool,∀ x y : {v : Fin 65 // v∈K.vertices},
        G.Adj x.val y.val → part x≠part y) :
    ∃ k,3≤k ∧ k≤7 ∧ k%2=1 ∧ Has G K.vertices k := by
  classical
  let L:=K.vertices
  let V:={v : Fin 65 // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let e:=Fintype.equivFin V
  let J:=labelled H
  have nonbip : ¬J.Bipartite := by
    rintro ⟨part,proper⟩
    apply odd
    refine ⟨fun v=>part (e v),?_⟩
    intro x y h
    apply proper (e x) (e y)
    change H.Adj (e.symm (e x)) (e.symm (e y))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h
  obtain ⟨g,⟨C⟩⟩:=(c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) nonbip
  let δ:=floor L.length
  have minimum (v) : δ≤J.degreeIn (List.finRange (Fintype.card V)) v := by
    unfold J
    rw [labelled_degree]
    have same := family_degree G L K.once (e.symm v)
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ (e.symm v).property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length := family_order L K.once
  have degree : 10≤δ ∧ Fintype.card V≤4*δ := by
    have hi : L.length≤65:=K.upper
    unfold δ floor;split_ifs <;>omega
  have lower:=((c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) C)
  have isOdd:=((c9General% RamseyC9.Graph.ShortestOddCycle.odd) C)
  have small : g≤7 := by
    by_contra large
    have bound : (δ-2+2)*g≤2*Fintype.card V :=
      (c9General% RamseyC9.Graph.ShortestOddCycle.degree_le_twice_order) C
        (by omega) (by intro v;have h:=minimum v;omega)
    rw [show δ-2+2=δ by omega] at bound
    have many := Nat.mul_le_mul_left δ (by omega : 9≤g)
    omega
  let P:Fin g→Fin (Fintype.card V):=(c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C
  have once : Function.Injective P:=(c9General% RamseyC9.Graph.ShortestOddCycle.injective) C
  exact ⟨g,by omega,small,by omega,fun i=>(e.symm (P i)).val,
    Subtype.val_injective.comp (e.symm.injective.comp once),fun i=>(e.symm (P i)).property,
    (c9General% RamseyC9.Graph.ShortestOddCycle.rim) C⟩

theorem contains (K : Core G) (odd :
    ¬∃ part : {v : Fin 65 // v∈K.vertices}→Bool,∀ x y : {v : Fin 65 // v∈K.vertices},
        G.Adj x.val y.val → part x≠part y)
    (absent : ¬Has G K.vertices 17) : ¬TriangleFree G K.vertices := by
  classical
  intro tri
  obtain ⟨k,lo,hi,oddK,ring⟩:=seed K odd
  let f (l : Nat) := l%2=1 ∧ 3≤l ∧ Has G K.vertices l
  let c:=Nat.findGreatest f 15
  have m : c≤15 := Nat.findGreatest_le _
  have found : f c:=Nat.findGreatest_spec (P:=f) (m:=k) (by omega) ⟨oddK,lo,ring⟩
  obtain ⟨o,l,C,once,inside,edge⟩:=found
  have old : c≠3 := by
    intro eq
    have bad : Has G K.vertices 3 := eq ▸ (show Has G K.vertices c from ⟨C,once,inside,edge⟩)
    obtain ⟨D,_,h,e⟩:=bad
    exact tri _ (h 0) _ (h 1) _ (h 2) (e 0) (e 1) (e 2)
  have none : ¬Has G K.vertices (c+2) := by
    intro better
    by_cases short : c+2≤15
    · have bigger : c+2≤c:=Nat.le_findGreatest (P:=f) short ⟨by omega,by omega,better⟩
      omega
    exact absent ((show c+2=17 by omega) ▸ better)
  exact excluded K tri ⟨l,C,once,inside,edge,none⟩ (by omega) o (by omega)

theorem frontier (lim : C17Front.Limit) (colour : Erdos556.EdgeColouring 65) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 17 colour) :
    ∃ blue,∃ K : Core (colourGraph colour sym blue),
      (¬TriangleFree (colourGraph colour sym blue) K.vertices) ∧
      ∀ D : Set {v : Fin 65 // v∈K.vertices}, D.ncard<links K.vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym blue)).induce
           {v|v∈K.vertices}).induce Dᶜ).Connected := by
  obtain ⟨blue,K,odd,network⟩:=C17DenseCore.frontier lim colour sym absent
  refine ⟨blue,K,contains K odd ?_,network⟩
  rintro ⟨C,once,_,edge⟩
  exact absent ⟨C,once,blue,fun i=>(edge i).2⟩

#print axioms contains
#print axioms frontier
end Erdos556External.C17Triangle

namespace Erdos556External.C17End
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

open C17DenseCore

def Extend : Prop := ∀ {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (_minimum : ∀ v,δ≤degree G.Adj v) (_lower : 33≤Fintype.card V)
    (_density : Fintype.card V+3≤4*δ) (_degreeFloor : 12≤δ)
    (_volume : Fintype.card V-3<3*(δ-3+1+5)+5)
    (_connected : ∀ S : Set V,S.ncard<8 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (_close : G.Adj (triangle.vertex 2) (triangle.vertex 0)),
    (labelled G).HasCycleLength 17

theorem go (lim : C17Front.Limit) (cycle_of_triangle : Extend) : RamseyProperty 17 65 := by
  classical
  intro colour sym
  by_contra absent
  obtain ⟨blue,K,triangle,network⟩:=C17Triangle.frontier lim colour sym absent
  apply triangle
  intro x hx y hy z hz xy yz zx
  let G := colourGraph colour sym blue
  let L:=K.vertices
  let V:={v : Fin 65 // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let δ:=C17DenseCore.floor L.length
  have minimum (v : V) : δ≤degree H.Adj v := by
    have same:=family_degree G L K.once v
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ v.property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length :=family_order L K.once
  have lower : 33≤L.length:=K.lower
  have upper : L.length≤65:=K.upper
  have valid : Fintype.card V+3≤4*δ ∧ 12≤δ ∧ Fintype.card V-3<3*(δ-3+1+5)+5 := by
    unfold δ C17DenseCore.floor;split_ifs <;>omega
  have connected : ∀ S : Set V,S.ncard<8 → (H.induce Sᶜ).Connected := by
    intro S small
    exact network S (by unfold C17DenseCore.links;omega)
  let u : V:=⟨x,hx⟩
  let v : V:=⟨y,hy⟩
  let w : V:=⟨z,hz⟩
  have uv : H.Adj u v:=xy
  have vw : H.Adj v w:=yz
  have wu : H.Adj w u:=zx
  let R : Path H.Adj 3 := Erdos556.IndexedPaths.ofList [u,v,w]
    ⟨by simp [List.nodup_cons,uv.ne,vw.ne,wu.symm.ne],
      .cons uv (.cons vw (.single _))⟩ rfl
  obtain ⟨C,once,rim⟩:=cycle_of_triangle H minimum (by omega) valid.1 valid.2.1 valid.2.2 connected R wu
  apply absent
  let actual : Fin 17 → Fin 65 := fun i=>((Fintype.equivFin V).symm (C i)).val
  refine ⟨actual,?_,blue,fun i=>(rim i).2⟩
  intro i j same
  exact once ((Fintype.equivFin V).symm.injective (Subtype.ext same))

#print axioms go
end Erdos556External.C17End
