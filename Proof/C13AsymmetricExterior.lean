module
public meta import Lean.PrivateName
import all C13StableCapTwentyOne
import all C13ExteriorRedPaths

/-! Christian Hissibini, private. Recruit the actual red and green
exterior stable sets shared by the asymmetric order-21 kernels. -/
namespace Erdos556External.C13AsymmetricExterior

open Erdos556 CommonNeighbourPools C13NearCutExterior
set_option autoImplicit false

macro "cliqueCountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CliqueForestRedPools name.getId))

structure Partition (colour : EdgeColouring 49) (red green : Fin 3)
    (A B U : List (Fin 49)) where
  Z : List (Fin 49)
  S : List (Fin 49)
  T : List (Fin 49)
  zSize : 16≤Z.length
  zND : Z.Nodup
  zInside : Z⊆S
  sInside : S⊆U
  tInside : T⊆U
  apartST : ∀ x∈S,x∉T
  sND : S.Nodup
  tND : T.Nodup
  aAndTND : (A++T).Nodup
  order : S.length+T.length=28
  noRedS : ∀ x∈S,∀ y∈S,x≠y → colour x y≠red
  noGreenAT : ∀ x∈A++T,∀ y∈A++T,x≠y → colour x y≠green
  greenT : ∀ x∈T, B.length-4≤(neighbours B colour green x).length
  redPaths : ∀ (g : Nat) (_three : 3≤g) (_closes : g≤7), ∀ x∈S,∀ y∈S,x≠y →
    ∃ p : OddWindows.Path (fun x y=>colour x y=red) (2*g-1),
      p.vertex ⟨0,by omega⟩=x ∧ p.vertex ⟨2*g-2,by omega⟩=y ∧
      ∀ i,p.vertex i∈S ∨ p.vertex i∈B

theorem recruit (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B U : List (Fin 49)) (aND : A.Nodup) (bND : B.Nodup) (uND : U.Nodup)
    (aSize : A.length=9) (bSize : 11≤B.length) (uSize : U.length=28)
    (outside : ∀ x∈U,x∉A ∧ x∉B)
    (clique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (blueCap : ∀ x∈U,(neighbours B colour blue x).length≤1)
    (cross : Across (RamseyC9.colourGraph colour symm green) A B)
    (within : Within (RamseyC9.colourGraph colour symm green) A B)
    (avoid : ¬MonochromaticCycle 13 colour) :
    Nonempty (Partition colour red green A B U) := by
  classical
  let thick (x : Fin 49) : Bool := decide (2≤(neighbours B colour green x).length)
  let H := U.filter thick
  let Z := U.filter (fun x=> !thick x)
  let redTest (x : Fin 49) : Bool := decide (4≤(neighbours B colour red x).length)
  let S := U.filter redTest
  let T := U.filter (fun x=> !redTest x)
  have hData (x : Fin 49) : x∈H ↔ x∈U ∧ 2≤(neighbours B colour green x).length := by simp [H,thick]
  have zData (x : Fin 49) : x∈Z ↔ x∈U ∧ (neighbours B colour green x).length<2 := by simp [Z,thick]
  have sData (x : Fin 49) : x∈S ↔ x∈U ∧ 4≤(neighbours B colour red x).length := by simp [S,redTest]
  have tData (x : Fin 49) : x∈T ↔ x∈U ∧ (neighbours B colour red x).length<4 := by simp [T,redTest]
  have noSide (x : Fin 49) (hx : x∈H) : ∀ a∈A,colour x a≠green := by
    obtain ⟨inU,count⟩ := (hData x).mp hx
    rcases sides colour symm green A B cross avoid x (outside x inU).1 (outside x inU).2 with first|last
    · exact first
    have no := CliqueForestRedPools.no_green_count colour green B x last
    omega
  have noWithin (x : Fin 49) (hx : x∈H) (y : Fin 49) (hy : y∈H) (ne : x≠y) : colour x y≠green := by
    obtain ⟨xu,xc⟩ := (hData x).mp hx
    obtain ⟨yu,yc⟩ := (hData y).mp hy
    exact strong_not_green colour symm green A B bND within avoid ne (outside x xu) (outside y yu) xc yc
  have stableAH (x : Fin 49) (hx : x∈A++H) (y : Fin 49) (hy : y∈A++H) (ne : x≠y) :
      colour x y≠green := by
    rcases List.mem_append.mp hx with a|h
    · rcases List.mem_append.mp hy with a'|h'
      · exact fun edge=>gb (edge.symm.trans (clique x a y a' ne))
      exact fun edge=>noSide y h' x a ((symm y x).trans edge)
    rcases List.mem_append.mp hy with a|h'
    · exact noSide x h y a
    exact noWithin x h y h' ne
  have ahND : (A++H).Nodup := List.nodup_append.mpr ⟨aND,uND.filter _,fun x hx y hy eq=>
    (outside y ((hData y).mp hy).1).1 (eq ▸ hx)⟩
  have hCap : A.length+H.length≤21 := by
    have bound := C13StableCapTwentyOne.stable_cap colour symm avoid green (A++H).toFinset (by
      intro x hx y hy edge
      exact stableAH x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) edge.1 edge.2)
    simpa only [List.toFinset_card_of_nodup ahND,List.length_append] using bound
  have negBool (f : Fin 49→Bool) : (fun x=>decide (¬f x=true))=(fun x=> !f x) := by
    funext x
    cases f x <;> decide
  have splitGreen : U.length=H.length+Z.length := by
    simpa only [H,Z,List.countP_eq_length_filter,negBool] using
      List.length_eq_countP_add_countP thick (l:=U)
  have zSize : 16≤Z.length := by omega
  have paletteCount (x : Fin 49) :
      B.length≤(neighbours B colour red x).length+
        (neighbours B colour blue x).length+(neighbours B colour green x).length :=
    (cliqueCountFact% Erdos556External.CliqueForestRedPools.degree_cover) colour red green blue rg rb gb B x
  have redZ (z : Fin 49) (hz : z∈Z) : B.length-2≤(neighbours B colour red z).length := by
    have bound := paletteCount z
    have blueBound := blueCap z ((zData z).mp hz).1
    have greenBound := ((zData z).mp hz).2
    omega
  have zSub : Z⊆S := by
    intro z hz
    exact (sData z).mpr ⟨((zData z).mp hz).1, (show 4≤B.length-2 by omega).trans (redZ z hz)⟩
  have tGreen (z : Fin 49) (hz : z∈T) : B.length-4≤(neighbours B colour green z).length := by
    have bound := paletteCount z
    have blueBound := blueCap z ((tData z).mp hz).1
    have redBound := ((tData z).mp hz).2
    omega
  have tSub : T⊆H := by
    intro z hz
    exact (hData z).mpr ⟨((tData z).mp hz).1,(show 2≤B.length-4 by omega).trans (tGreen z hz)⟩
  have routes (g : Nat) (three : 3≤g) (closes : g≤7) (x : Fin 49) (hx : x∈S)
      (y : Fin 49) (hy : y∈S) (ne : x≠y) :
      ∃ p : OddWindows.Path (fun x y=>colour x y=red) (2*g-1),
        p.vertex ⟨0,by omega⟩=x ∧ p.vertex ⟨2*g-2,by omega⟩=y ∧
        ∀ i,p.vertex i∈S ∨ p.vertex i∈B := by
    have ends (v : Fin 49) (hv : v∈S) (z : Fin 49) (hz : z∈Z) :
        2≤(common B colour red v z).length := by
      have overlap := degree_intersection B colour red v z
      have first := ((sData v).mp hv).2
      have second := redZ z hz
      omega
    have reserves (u : Fin 49) (hu : u∈Z) (v : Fin 49) (hv : v∈Z) :
        6≤(common B colour red u v).length := by
      have overlap := degree_intersection B colour red u v
      have first := redZ u hu
      have second := redZ v hv
      omega
    obtain ⟨p,first,last,support⟩ := C13ExteriorRedPaths.recruit three closes colour symm red B Z
      bND (uND.filter _) (by omega) ne (outside x ((sData x).mp hx).1).2
      (outside y ((sData y).mp hy).1).2
      (fun z hz v hv eq=>(outside z ((zData z).mp hz).1).2 (eq.symm ▸ hv))
      (ends x hx) (ends y hy) reserves
    refine ⟨p,first,last,fun i=>?_⟩
    rcases support i with fx|fy|z|b
    · exact Or.inl (fx.symm ▸ hx)
    · exact Or.inl (fy.symm ▸ hy)
    · exact Or.inl (zSub z)
    exact Or.inr b
  have noRed (x : Fin 49) (hx : x∈S) (y : Fin 49) (hy : y∈S) (ne : x≠y) : colour x y≠red := by
    intro edge
    obtain ⟨p,first,last,_⟩ := routes 7 (by decide) (by decide) x hx y hy ne
    refine avoid (UniformAlternating.close_simple_path colour red (by decide) p ?_)
    rw [last,first]
    exact (symm y x).trans edge
  refine ⟨⟨Z,S,T,zSize,uND.filter _,zSub,fun x hx=>((sData x).mp hx).1,fun x hx=>((tData x).mp hx).1,
    (fun x hx ht=>Nat.not_lt_of_ge ((sData x).mp hx).2 ((tData x).mp ht).2),
    uND.filter _,uND.filter _,?_,?_,noRed,?_,tGreen,routes⟩⟩
  · exact List.nodup_append.mpr ⟨aND,uND.filter _,fun x hx y hy eq=>
      (outside y ((tData y).mp hy).1).1 (eq ▸ hx)⟩
  · rw [←uSize]
    simpa only [S,T,List.countP_eq_length_filter,negBool] using
      (List.length_eq_countP_add_countP redTest (l:=U)).symm
  · intro x hx y hy
    exact stableAH x (List.mem_append.mpr ((List.mem_append.mp hx).imp id (fun h=>tSub h)))
      y (List.mem_append.mpr ((List.mem_append.mp hy).imp id (fun h=>tSub h)))

#print axioms recruit
end Erdos556External.C13AsymmetricExterior
