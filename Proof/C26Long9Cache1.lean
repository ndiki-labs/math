module
public meta import Lean.PrivateName
import all C28Long9Cache1
import all C28Long9Cache2
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long9
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C26Long9Cache1Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 9≤9 := by decide

private def r38 : Rule 9 := ⟨2,654820258320,9,40926266145,1,9,[⟨(1,2),10477124135440⟩,⟨(1,8),10403823360640⟩,⟨(1,9),10587686135680⟩,⟨(2,3),10477124166160⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(6,8),10413791261200⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(1,3),654820258320,1,3⟩,⟨(2,4),654820258320,2,4⟩],[⟨(1,3),(2,4),2,167633994529296⟩]⟩,⟨[⟨(2,5),654820258320,2,5⟩,⟨(4,6),654820258320,4,6⟩],[⟨(2,5),(4,6),1,10477224960528⟩]⟩,⟨[⟨(3,5),654820258320,3,5⟩,⟨(4,7),654820258320,4,7⟩],[⟨(3,5),(4,7),1,10478451044880⟩]⟩,⟨[⟨(5,7),654820258320,5,7⟩,⟨(6,9),654820258320,6,9⟩],[⟨(5,7),(6,9),1,10679341036048⟩]⟩,⟨[⟨(7,9),654820258320,7,9⟩],[]⟩]⟩
private theorem ready38 : r38.valid (C28ChordBounds.chord 174228559557649130214535101288479665160450)=true :=
  C28LongCover.complete r38 (C28ChordBounds.chord 174228559557649130214535101288479665160450) (by decide +kernel) (C28LongCover.check_sound r38 (by decide +kernel))
theorem value38 : Target.{u} 9 174228559557649130214535101288479665160450 174228559618496513777439837265106364531686 :=
  C26LongNumeric.leaf r38 (by decide) (by decide) ready38 (by decide +kernel) (by decide +kernel)
private def r39 : Rule 9 := ⟨2,654820258320,9,40926266145,1,9,[⟨(1,2),10477124135440⟩,⟨(1,4),10110793770880⟩,⟨(1,8),10403823360640⟩,⟨(1,9),10587686135680⟩,⟨(2,3),10477124166160⟩,⟨(2,8),10120393695760⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(6,8),10413791261200⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(1,3),654820258320,1,3⟩,⟨(2,4),654820258320,2,4⟩,⟨(2,5),654820258320,2,5⟩],[⟨(1,3),(2,4),2,167633994529296⟩,⟨(1,3),(2,5),1,10477131414032⟩,⟨(2,4),(2,5),1,10121672746880⟩]⟩,⟨[⟨(3,5),654820258320,3,5⟩],[]⟩,⟨[⟨(5,7),654820258320,5,7⟩,⟨(6,9),654820258320,6,9⟩],[⟨(5,7),(6,9),1,10679341036048⟩]⟩,⟨[⟨(7,9),654820258320,7,9⟩],[]⟩]⟩
private theorem ready39 : r39.valid (C28ChordBounds.chord 174228559557649130214535245403667741016322)=true :=
  C28LongCover.complete r39 (C28ChordBounds.chord 174228559557649130214535245403667741016322) (by decide +kernel) (C28LongCover.check_sound r39 (by decide +kernel))
theorem value39 : Target.{u} 9 174228559557649130214535245403667741016322 174228559618496513777439981380294440387558 :=
  C26LongNumeric.leaf r39 (by decide) (by decide) ready39 (by decide +kernel) (by decide +kernel)
private abbrev r40 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r79
private theorem ready40 : r40.valid (C28ChordBounds.chord 174225901101657560382789293676558127726850)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready79
theorem value40 : Target.{u} 9 174225901101657560382789293676558127726850 174228559577931694570136640534598961071014 :=
  C26LongNumeric.leaf r40 (by decide) (by decide) ready40 (by decide +kernel) (by decide +kernel)
theorem value199 : Target.{u} 9 174225901101657560382789293676695566680322 174228559598214413658797988188564303905774 :=
  C26LongNumeric.leaf r40 (by decide) (by decide) ready40 (by decide +kernel) (by decide +kernel)
private def r41 : Rule 9 := ⟨2,654820258320,9,40926266145,1,9,[⟨(1,2),10477124135440⟩,⟨(1,3),10040077805440⟩,⟨(1,7),10478128678240⟩,⟨(1,8),10047092918800⟩,⟨(1,9),10587686135680⟩,⟨(2,3),10477124166160⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(2,4),654820258320,2,4⟩,⟨(3,5),654820258320,3,5⟩],[⟨(2,4),(3,5),2,167634103738896⟩]⟩,⟨[⟨(2,5),654820258320,2,5⟩,⟨(4,6),654820258320,4,6⟩],[⟨(2,5),(4,6),1,10477224960528⟩]⟩,⟨[⟨(6,8),654820258320,6,8⟩,⟨(7,9),654820258320,7,9⟩],[⟨(6,8),(7,9),2,170942488916496⟩]⟩,⟨[⟨(6,9),654820258320,6,9⟩],[]⟩]⟩
private theorem ready41 : r41.valid (C28ChordBounds.chord 174225901101657560382789293676558127726914)=true :=
  C28LongCover.complete r41 (C28ChordBounds.chord 174225901101657560382789293676558127726914) (by decide +kernel) (C28LongCover.check_sound r41 (by decide +kernel))
theorem value41 : Target.{u} 9 174225901101657560382789293676558127726914 174228559577931694570136640534598961071078 :=
  C26LongNumeric.leaf r41 (by decide) (by decide) ready41 (by decide +kernel) (by decide +kernel)
private abbrev r42 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r80
private theorem ready42 : r42.valid (C28ChordBounds.chord 174225901142222379590092634524452630298882)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready80
theorem value42 : Target.{u} 9 174225901142222379590092634524452630298882 174228559618496513777439981382493463643110 :=
  C26LongNumeric.leaf r42 (by decide) (by decide) ready42 (by decide +kernel) (by decide +kernel)
private abbrev r43 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r86
private theorem ready43 : r43.valid (C28ChordBounds.chord 174225901101657560383969885295076515774722)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready86
theorem value43 : Target.{u} 9 174225901101657560383969885295076515774722 174228559618496513778620428888022799090662 :=
  C26LongNumeric.leaf r43 (by decide) (by decide) ready43 (by decide +kernel) (by decide +kernel)
private abbrev r44 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r89
private theorem ready44 : r44.valid (C28ChordBounds.chord 174225901101657560383970029410264591630594)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready89
theorem value44 : Target.{u} 9 174225901101657560383970029410264591630594 174228559618496513778620573003210874946534 :=
  C26LongNumeric.leaf r44 (by decide) (by decide) ready44 (by decide +kernel) (by decide +kernel)
private abbrev r45 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r90
private theorem ready45 : r45.valid (C28ChordBounds.chord 174225901101657560382789293674359121248514)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready90
theorem value45 : Target.{u} 9 174225901101657560382789293674359121248514 174228559577931694571317232154766633337830 :=
  C26LongNumeric.leaf r45 (by decide) (by decide) ready45 (by decide +kernel) (by decide +kernel)
theorem value46 : Target.{u} 9 174225901142222379590092634522253623820546 174228559618496513778620573000462112654310 :=
  C26LongNumeric.leaf r45 (by decide) (by decide) ready45 (by decide +kernel) (by decide +kernel)
private def r47 : Rule 9 := ⟨2,654820258320,9,40925147664,0,9,[⟨(0,1),10477124133280⟩,⟨(0,3),10039610131360⟩,⟨(0,5),10340152853920⟩,⟨(0,7),10450247182240⟩,⟨(1,2),10477124135440⟩,⟨(1,3),10040077805440⟩,⟨(1,7),10047092924800⟩,⟨(1,8),10047092918800⟩,⟨(1,9),10587686135680⟩,⟨(2,3),10477124166160⟩,⟨(2,7),10330523203600⟩,⟨(2,9),10592267434000⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,7),10340758921600⟩,⟨(5,8),10340307055120⟩,⟨(7,8),10490295366160⟩,⟨(7,9),10614563086720⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(0,8),627943307280,0,2⟩],[]⟩,⟨[⟨(2,4),654820258320,2,4⟩,⟨(3,9),627943307280,7,9⟩],[⟨(2,4),(3,9),2,170641807800336⟩]⟩,⟨[⟨(4,9),627943307280,6,9⟩],[]⟩]⟩
private theorem ready47 : r47.valid (C28ChordBounds.chord 174225901142222379590092634524452647076098)=true :=
  C28LongCover.complete r47 (C28ChordBounds.chord 174225901142222379590092634524452647076098) (by decide +kernel) (C28LongCover.check_sound r47 (by decide +kernel))
theorem value47 : Target.{u} 9 174225901142222379590092634524452647076098 174228559618496513778620573002661135909862 :=
  C26LongNumeric.leaf r47 (by decide) (by decide) ready47 (by decide +kernel) (by decide +kernel)
private abbrev r48 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache2 Erdos556External.TeamC28Long9.r99
private theorem ready48 : r48.valid (C28ChordBounds.chord 174225901101657560382789293674908877062402)=true :=
  C26Long9Cache1Imported% C28Long9Cache2 Erdos556External.TeamC28Long9.ready99
theorem value48 : Target.{u} 9 174225901101657560382789293674908877062402 174228559577931694571317232155316389151718 :=
  C26LongNumeric.leaf r48 (by decide) (by decide) ready48 (by decide +kernel) (by decide +kernel)
private abbrev r49 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache2 Erdos556External.TeamC28Long9.r100
private theorem ready49 : r49.valid (C28ChordBounds.chord 174225901142222379590092634522803379634434)=true :=
  C26Long9Cache1Imported% C28Long9Cache2 Erdos556External.TeamC28Long9.ready100
theorem value49 : Target.{u} 9 174225901142222379590092634522803379634434 174228559618496513778620573003210891723750 :=
  C26LongNumeric.leaf r49 (by decide) (by decide) ready49 (by decide +kernel) (by decide +kernel)
private abbrev r50 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r58
private theorem ready50 : r50.valid (C28ChordBounds.chord 174225901101657560382789293674359138025474)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready58
theorem value50 : Target.{u} 9 174225901101657560382789293674359138025474 174228559598214104174968893569865387606882 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
theorem value140 : Target.{u} 9 174225901101657560382789293674359139074050 174228559618496668521125330552258438103714 :=
  C26LongNumeric.leaf r50 (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
private abbrev r51 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r59
private theorem ready51 : r51.valid (C28ChordBounds.chord 174225901101657560382789293676558161281026)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready59
theorem value51 : Target.{u} 9 174225901101657560382789293676558161281026 174228559598214104174968893572064410862434 :=
  C26LongNumeric.leaf r51 (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
private def r52 : Rule 9 := ⟨2,654820258320,9,36344967696,0,8,[⟨(0,1),10477124133280⟩,⟨(0,6),10475730654880⟩,⟨(0,8),9973792143520⟩,⟨(1,2),10477124135440⟩,⟨(2,3),10477124166160⟩,⟨(2,8),10488901887760⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(0,3),654820258320,0,3⟩,⟨(1,4),654820258320,1,4⟩],[⟨(0,3),(1,4),2,167633994458016⟩]⟩,⟨[⟨(4,6),654820258320,4,6⟩,⟨(5,7),654820258320,5,7⟩],[⟨(4,6),(5,7),2,167655502000656⟩]⟩,⟨[⟨(4,7),654820258320,4,7⟩,⟨(5,8),654820258320,5,8⟩],[⟨(4,7),(5,8),2,167904895316496⟩]⟩,⟨[⟨(6,8),654820258320,6,8⟩],[]⟩]⟩
private theorem ready52 : r52.valid (C28ChordBounds.chord 174225901101657560382789293674359146414082)=true :=
  C28LongCover.complete r52 (C28ChordBounds.chord 174225901101657560382789293674359146414082) (by decide +kernel) (C28LongCover.check_sound r52 (by decide +kernel))
theorem value52 : Target.{u} 9 174225901101657560382789293674359146414082 174228559598214104174968893572064419251042 :=
  C26LongNumeric.leaf r52 (by decide) (by decide) ready52 (by decide +kernel) (by decide +kernel)
theorem value141 : Target.{u} 9 174225901101657560382789293674359147462658 174228559618496668521125330552258446492322 :=
  C26LongNumeric.leaf r52 (by decide) (by decide) ready52 (by decide +kernel) (by decide +kernel)
private abbrev r53 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r61
private theorem ready53 : r53.valid (C28ChordBounds.chord 174225901101657560382789293674359138025478)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready61
theorem value53 : Target.{u} 9 174225901101657560382789293674359138025478 174228559598214104174968893572064415056742 :=
  C26LongNumeric.leaf r53 (by decide) (by decide) ready53 (by decide +kernel) (by decide +kernel)
private abbrev r55 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r63
private theorem ready55 : r55.valid (C28ChordBounds.chord 174225901121939969986440964098306389311490)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready63
theorem value55 : Target.{u} 9 174225901121939969986440964098306389311490 174228559618496513778620563995461906334566 :=
  C26LongNumeric.leaf r55 (by decide) (by decide) ready55 (by decide +kernel) (by decide +kernel)
private def r56 : Rule 9 := ⟨2,654820258320,9,36344967696,0,8,[⟨(0,1),10477124133280⟩,⟨(0,2),9996642562720⟩,⟨(0,5),10473028404640⟩,⟨(0,6),10475730654880⟩,⟨(0,7),10472542836640⟩,⟨(0,8),9973792143520⟩,⟨(1,2),10477124135440⟩,⟨(2,3),10477124166160⟩,⟨(2,7),10472542873360⟩,⟨(2,8),10488901887760⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(5,7),10473182605840⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(1,3),654820258320,1,3⟩],[]⟩,⟨[⟨(1,4),654820258320,1,4⟩],[]⟩,⟨[⟨(4,6),654820258320,4,6⟩,⟨(5,8),654820258320,5,8⟩],[⟨(4,6),(5,8),1,10494058705424⟩]⟩,⟨[⟨(6,8),654820258320,6,8⟩],[]⟩]⟩
private theorem ready56 : r56.valid (C28ChordBounds.chord 174225901121939969986440964098306397700098)=true :=
  C28LongCover.complete r56 (C28ChordBounds.chord 174225901121939969986440964098306397700098) (by decide +kernel) (C28LongCover.check_sound r56 (by decide +kernel))
theorem value56 : Target.{u} 9 174225901121939969986440964098306397700098 174228559618496513778620563995461914723174 :=
  C26LongNumeric.leaf r56 (by decide) (by decide) ready56 (by decide +kernel) (by decide +kernel)
private abbrev r58 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r66
private theorem ready58 : r58.valid (C28ChordBounds.chord 174225901101657560382789302681558392766466)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready66
theorem value58 : Target.{u} 9 174225901101657560382789302681558392766466 174228559577931694571317232155316422705958 :=
  C26LongNumeric.leaf r58 (by decide) (by decide) ready58 (by decide +kernel) (by decide +kernel)
private def r60 : Rule 9 := ⟨2,654820258320,9,36344967696,0,8,[⟨(0,1),10477124133280⟩,⟨(0,8),9973792143520⟩,⟨(1,2),10477124135440⟩,⟨(1,7),10478128678240⟩,⟨(2,3),10477124166160⟩,⟨(2,4),10477123183120⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(4,6),10477208154640⟩,⟨(4,8),9973808138080⟩,⟨(5,6),10477209137680⟩,⟨(5,8),9973792409440⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(0,3),654820258320,0,3⟩],[]⟩,⟨[⟨(4,7),654820258320,4,7⟩,⟨(5,7),654820258320,5,7⟩,⟨(6,8),654820258320,6,8⟩],[⟨(4,7),(5,7),1,9973797467488⟩,⟨(4,7),(6,8),2,167909502824976⟩,⟨(5,7),(6,8),2,167909503808016⟩]⟩]⟩
private theorem ready60 : r60.valid (C28ChordBounds.chord 174225901101657560382789302681558392766530)=true :=
  C28LongCover.complete r60 (C28ChordBounds.chord 174225901101657560382789302681558392766530) (by decide +kernel) (C28LongCover.check_sound r60 (by decide +kernel))
theorem value60 : Target.{u} 9 174225901101657560382789302681558392766530 174228559618496513778620573003210925278054 :=
  C26LongNumeric.leaf r60 (by decide) (by decide) ready60 (by decide +kernel) (by decide +kernel)
private abbrev r61 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r69
private theorem ready61 : r61.valid (C28ChordBounds.chord 174225901101657560382789293674359138025602)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready69
theorem value61 : Target.{u} 9 174225901101657560382789293674359138025602 174228559618496513778620500943417859900390 :=
  C26LongNumeric.leaf r61 (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
theorem value62 : Target.{u} 9 174225901101657560382789293676558161281154 174228559598214104174968830521669631869926 :=
  C26LongNumeric.leaf r61 (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
theorem value114 : Target.{u} 9 174225901101657560385150476915793960632450 174228559598214413662339898157468454486702 :=
  C26LongNumeric.leaf r61 (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
private abbrev r63 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r71
private theorem ready63 : r63.valid (C28ChordBounds.chord 174225901121939969986440964100505412567170)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready71
theorem value63 : Target.{u} 9 174225901121939969986440964100505412567170 174228559618496513778620500945616883155942 :=
  C26LongNumeric.leaf r63 (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
private abbrev r64 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r72
private theorem ready64 : r64.valid (C28ChordBounds.chord 174225901101657560382789293674359142219906)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready72
theorem value64 : Target.{u} 9 174225901101657560382789293674359142219906 174228559618496513778620500945616887350246 :=
  C26LongNumeric.leaf r64 (by decide) (by decide) ready64 (by decide +kernel) (by decide +kernel)
private abbrev r65 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r73
private theorem ready65 : r65.valid (C28ChordBounds.chord 174225901101657560382789365731953175953538)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready73
theorem value65 : Target.{u} 9 174225901101657560382789365731953175953538 174228559618496513778620573003210925278182 :=
  C26LongNumeric.leaf r65 (by decide) (by decide) ready65 (by decide +kernel) (by decide +kernel)
theorem value211 : Target.{u} 9 174225901101657560382789365732090614907010 174228559598214413661159171429999148532718 :=
  C26LongNumeric.leaf r65 (by decide) (by decide) ready65 (by decide +kernel) (by decide +kernel)
theorem value282 : Target.{u} 9 174225901101657560382789383746351685435522 174225901162505098691740877317526771204842 :=
  C26LongNumeric.leaf r65 (by decide) (by decide) ready65 (by decide +kernel) (by decide +kernel)
private abbrev r66 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r44
private theorem ready66 : r66.valid (C28ChordBounds.chord 174225901101657560382789293674359104471050)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready44
theorem value66 : Target.{u} 9 174225901101657560382789293674359104471050 174228559577931694570136640532880982541006 :=
  C26LongNumeric.leaf r66 (by decide) (by decide) ready66 (by decide +kernel) (by decide +kernel)
theorem value67 : Target.{u} 9 174225901101657560382789293674359104471082 174228559577931694570136640532880982016750 :=
  C26LongNumeric.leaf r66 (by decide) (by decide) ready66 (by decide +kernel) (by decide +kernel)
theorem value252 : Target.{u} 9 174225901101657560382789311688757613953034 174225901162504789203189281108519071515370 :=
  C26LongNumeric.leaf r66 (by decide) (by decide) ready66 (by decide +kernel) (by decide +kernel)
private def r68 : Rule 9 := ⟨1,654820258320,5,414770,2,6,[⟨(2,3),10477124166160⟩,⟨(2,4),10477124592400⟩,⟨(2,6),10477205795920⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩],[⟨[⟨(2,5),654820258320,2,5⟩,⟨(3,6),654820258320,3,6⟩],[⟨(2,5),(3,6),2,167635581248016⟩]⟩,⟨[⟨(3,5),654820258320,3,5⟩,⟨(4,6),654820258320,4,6⟩],[⟨(3,5),(4,6),2,167635599372816⟩]⟩]⟩
private theorem ready68 : r68.valid (C28ChordBounds.chord 174225901101657560382789293674359104995362)=true :=
  C28LongCover.complete r68 (C28ChordBounds.chord 174225901101657560382789293674359104995362) (by decide +kernel) (C28LongCover.check_sound r68 (by decide +kernel))
theorem value68 : Target.{u} 9 174225901101657560382789293674359104995370 174228559577931694570136640532880982541038 :=
  C26LongNumeric.leaf r68 (by decide) (by decide) ready68 (by decide +kernel) (by decide +kernel)
private abbrev r69 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r49
private theorem ready69 : r69.valid (C28ChordBounds.chord 174225901142222379590092634522253607043082)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready49
theorem value69 : Target.{u} 9 174225901142222379590092634522253607043082 174228559618496513777439981380775485113070 :=
  C26LongNumeric.leaf r69 (by decide) (by decide) ready69 (by decide +kernel) (by decide +kernel)
private abbrev r70 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r51
private theorem ready70 : r70.valid (C28ChordBounds.chord 174225901101657560382789293674908860284938)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready51
theorem value70 : Target.{u} 9 174225901101657560382789293674908860284938 174228559618496513777439981381325240402670 :=
  C26LongNumeric.leaf r70 (by decide) (by decide) ready70 (by decide +kernel) (by decide +kernel)
private def r72 : Rule 9 := ⟨2,654820258320,9,40926266145,1,9,[⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(1,9),10587686135680⟩,⟨(2,3),10477124166160⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(1,3),654820258320,1,3⟩,⟨(2,4),654820258320,2,4⟩,⟨(2,5),654820258320,2,5⟩],[⟨(1,3),(2,4),2,167633994529296⟩,⟨(1,3),(2,5),1,10477131414032⟩,⟨(2,4),(2,5),1,10477131441200⟩]⟩,⟨[⟨(3,5),654820258320,3,5⟩],[]⟩,⟨[⟨(5,7),654820258320,5,7⟩,⟨(6,8),654820258320,6,8⟩],[⟨(5,7),(6,8),2,167909503808016⟩]⟩,⟨[⟨(5,8),654820258320,5,8⟩,⟨(6,9),654820258320,6,9⟩],[⟨(5,8),(6,9),2,170869004710416⟩]⟩,⟨[⟨(7,9),654820258320,7,9⟩],[]⟩]⟩
private theorem ready72 : r72.valid (C28ChordBounds.chord 174225901101657560382789293674359104471306)=true :=
  C28LongCover.complete r72 (C28ChordBounds.chord 174225901101657560382789293674359104471306) (by decide +kernel) (C28LongCover.check_sound r72 (by decide +kernel))
theorem value72 : Target.{u} 9 174225901101657560382789293674359104471306 174228559618496513777439981381325240927214 :=
  C26LongNumeric.leaf r72 (by decide) (by decide) ready72 (by decide +kernel) (by decide +kernel)
private def r73 : Rule 9 := ⟨2,654820258320,9,36344967696,0,8,[⟨(0,1),10477124133280⟩,⟨(0,8),9973792143520⟩,⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(2,3),10477124166160⟩,⟨(2,8),9975740388400⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(0,3),654820258320,0,3⟩],[]⟩,⟨[⟨(4,6),654820258320,4,6⟩,⟨(5,7),654820258320,5,7⟩],[⟨(4,6),(5,7),2,167655502000656⟩]⟩,⟨[⟨(4,7),654820258320,4,7⟩,⟨(5,8),654820258320,5,8⟩],[⟨(4,7),(5,8),2,167904895316496⟩]⟩,⟨[⟨(6,8),654820258320,6,8⟩],[]⟩]⟩
private theorem ready73 : r73.valid (C28ChordBounds.chord 174225901101657560382789293674359138025482)=true :=
  C28LongCover.complete r73 (C28ChordBounds.chord 174225901101657560382789293674359138025482) (by decide +kernel) (C28LongCover.check_sound r73 (by decide +kernel))
theorem value73 : Target.{u} 9 174225901101657560382789293674359138025482 174228559618496513777439981381325274481582 :=
  C26LongNumeric.leaf r73 (by decide) (by decide) ready73 (by decide +kernel) (by decide +kernel)
private def r74 : Rule 9 := ⟨2,654820258320,9,36344967696,0,8,[⟨(0,1),10477124133280⟩,⟨(0,8),9973792143520⟩,⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(1,7),10478128678240⟩,⟨(2,3),10477124166160⟩,⟨(2,8),9975740388400⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(5,8),9973792409440⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(0,3),654820258320,0,3⟩],[]⟩,⟨[⟨(4,6),654820258320,4,6⟩,⟨(5,7),654820258320,5,7⟩],[⟨(4,6),(5,7),2,167655502000656⟩]⟩,⟨[⟨(4,7),654820258320,4,7⟩,⟨(6,8),654820258320,6,8⟩],[⟨(4,7),(6,8),1,10494343918096⟩]⟩]⟩
private theorem ready74 : r74.valid (C28ChordBounds.chord 174225901101657560382789293674359138025546)=true :=
  C28LongCover.complete r74 (C28ChordBounds.chord 174225901101657560382789293674359138025546) (by decide +kernel) (C28LongCover.check_sound r74 (by decide +kernel))
theorem value74 : Target.{u} 9 174225901101657560382789293674359138025546 174228559618496513777439981381325274481646 :=
  C26LongNumeric.leaf r74 (by decide) (by decide) ready74 (by decide +kernel) (by decide +kernel)
private abbrev r75 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r54
private theorem ready75 : r75.valid (C28ChordBounds.chord 174225901101657560382789293675458616098826)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready54
theorem value75 : Target.{u} 9 174225901101657560382789293675458616098826 174228559618496513777439981382424752554990 :=
  C26LongNumeric.leaf r75 (by decide) (by decide) ready75 (by decide +kernel) (by decide +kernel)
private def r76 : Rule 9 := ⟨2,654820258320,10,654820258320,0,9,[⟨(0,1),10477124133280⟩,⟨(0,3),9975185621920⟩,⟨(0,8),9973792143520⟩,⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(1,7),10454828481040⟩,⟨(1,9),10587773228080⟩,⟨(2,3),10477124166160⟩,⟨(2,8),9975740388400⟩,⟨(3,4),10477124596240⟩,⟨(3,9),10596848730640⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(0,4),623449101360,0,2⟩,⟨(3,5),654820258320,3,5⟩],[⟨(0,4),(3,5),2,159602970408096⟩]⟩,⟨[⟨(0,5),623449101360,0,3⟩,⟨(2,6),623449101360,4,7⟩],[⟨(0,5),(2,6),1,10477222708640⟩]⟩,⟨[⟨(1,8),623449101360,6,8⟩,⟨(2,7),623449101360,5,7⟩],[⟨(1,8),(2,7),2,167817986331696⟩]⟩,⟨[⟨(2,9),623449101360,7,9⟩],[]⟩,⟨[⟨(3,6),654820258320,3,6⟩],[]⟩,⟨[⟨(6,8),654820258320,6,8⟩,⟨(7,9),654820258320,7,9⟩],[⟨(6,8),(7,9),2,170942488916496⟩]⟩,⟨[⟨(6,9),654820258320,6,9⟩],[]⟩]⟩
private theorem ready76 : r76.valid (C28ChordBounds.chord 174225901101657560382789293675458649653258)=true :=
  C28LongCover.complete r76 (C28ChordBounds.chord 174225901101657560382789293675458649653258) (by decide +kernel) (C28LongCover.check_sound r76 (by decide +kernel))
theorem value76 : Target.{u} 9 174225901101657560382789293675458649653258 174228559618496513777439981382424786109422 :=
  C26LongNumeric.leaf r76 (by decide) (by decide) ready76 (by decide +kernel) (by decide +kernel)
private abbrev r77 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r55
private theorem ready77 : r77.valid (C28ChordBounds.chord 174225901101657560382789293674359112859658)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready55
theorem value77 : Target.{u} 9 174225901101657560382789293674359112859658 174228559577931694570136640534530291925998 :=
  C26LongNumeric.leaf r77 (by decide) (by decide) ready77 (by decide +kernel) (by decide +kernel)
theorem value110 : Target.{u} 9 174225901101657560385150476915793935466506 174228559598214104177330076812399696151214 :=
  C26LongNumeric.leaf r77 (by decide) (by decide) ready77 (by decide +kernel) (by decide +kernel)
private def r78 : Rule 9 := ⟨2,654820258320,9,36344967696,0,8,[⟨(0,1),10477124133280⟩,⟨(0,6),10475730654880⟩,⟨(0,8),10330522613920⟩,⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(2,3),10477124166160⟩,⟨(2,6),10475738125360⟩,⟨(2,8),10488901887760⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(4,8),10489474519600⟩,⟨(5,6),10477209137680⟩,⟨(5,8),10340307055120⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(0,3),654820258320,0,3⟩,⟨(4,7),654820258320,4,7⟩],[⟨(0,3),(4,7),1,10330662052768⟩]⟩,⟨[⟨(5,7),654820258320,5,7⟩,⟨(6,8),654820258320,6,8⟩],[⟨(5,7),(6,8),2,167909503808016⟩]⟩]⟩
private theorem ready78 : r78.valid (C28ChordBounds.chord 174225901142222379590092634522253615431690)=true :=
  C28LongCover.complete r78 (C28ChordBounds.chord 174225901142222379590092634522253615431690) (by decide +kernel) (C28LongCover.check_sound r78 (by decide +kernel))
theorem value78 : Target.{u} 9 174225901142222379590092634522253615431690 174228559618496513777439981382424794498030 :=
  C26LongNumeric.leaf r78 (by decide) (by decide) ready78 (by decide +kernel) (by decide +kernel)
private abbrev r79 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r56
private theorem ready79 : r79.valid (C28ChordBounds.chord 174225901101657560383969885295076515774474)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready56
theorem value79 : Target.{u} 9 174225901101657560383969885295076515774474 174228559618496513778620573003142205801454 :=
  C26LongNumeric.leaf r79 (by decide) (by decide) ready79 (by decide +kernel) (by decide +kernel)
theorem value253 : Target.{u} 9 174225901101657560383969903309475025256458 174225901162504789204369872729236482818794 :=
  C26LongNumeric.leaf r79 (by decide) (by decide) ready79 (by decide +kernel) (by decide +kernel)
theorem value573 : Target.{u} 9 174225901101657560383969921323873534738442 174228559618496823265991604611243513218030 :=
  C26LongNumeric.leaf r79 (by decide) (by decide) ready79 (by decide +kernel) (by decide +kernel)
private abbrev r80 : Rule 9 :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r57
private theorem ready80 : r80.valid (C28ChordBounds.chord 174225901101657560382789293674427823947786)=true :=
  C26Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready57
theorem value80 : Target.{u} 9 174225901101657560382789293674427823947786 174228559618496513778620573003210924753902 :=
  C26LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value125 : Target.{u} 9 174225901101657560385150476915862646554698 174228559618496513780981747237446484231150 :=
  C26LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value726 : Target.{u} 9 174225901101657560382789293674702701854730 174228559618496359043199139997661865968622 :=
  C26LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
theorem value1175 : Target.{u} 9 174225901101657560382789293674427823947802 174228559618496978013218773680600036672510 :=
  C26LongNumeric.leaf r80 (by decide) (by decide) ready80 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long9
