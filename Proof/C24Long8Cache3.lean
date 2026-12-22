module
public meta import Lean.PrivateName
import all C26Long8Cache2
import all C28Long8Cache3
import all C24LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC24Long8
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C24Long8Cache3Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r134 : Rule 8 := ⟨1,36344967696,5,410400,0,6,[⟨(0,2),581518496400⟩,⟨(0,3),581519352720⟩,⟨(0,4),581518365840⟩,⟨(0,6),580378646160⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),580515083280⟩,⟨(3,4),581519880720⟩,⟨(3,6),580417639440⟩,⟨(4,6),581586727440⟩],[]⟩
private theorem ready134 : r134.valid (C28ChordBounds.chord 1329238137067089541503677042791809026)=true :=
  C28LongCover.complete r134 (C28ChordBounds.chord 1329238137067089541503677042791809026) (by decide +kernel) (C28LongCover.check_sound r134 (by decide +kernel))
theorem value134 : Target.{u} 8 21 4 1329238137067089541503677042791809026 1329258419940923069179432089249644966 :=
  C24LongNumeric.leaf r134 (by decide) (by decide) (by decide) ready134 (by decide +kernel) (by decide +kernel)
private def r135 : Rule 8 := ⟨1,36344967696,5,344864,0,5,[⟨(0,2),581518496400⟩,⟨(0,3),581519352720⟩,⟨(0,4),581518365840⟩,⟨(0,5),581499499920⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581501817360⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(4,5),581524795920⟩],[]⟩
private theorem ready135 : r135.valid (C28ChordBounds.chord 1329238137067090722095297210447298562)=true :=
  C28LongCover.complete r135 (C28ChordBounds.chord 1329238137067090722095297210447298562) (by decide +kernel) (C28LongCover.check_sound r135 (by decide +kernel))
theorem value135 : Target.{u} 8 21 4 1329238137067090722095297210447298562 1329258419940924249771052806660948390 :=
  C24LongNumeric.leaf r135 (by decide) (by decide) (by decide) ready135 (by decide +kernel) (by decide +kernel)
private def r136 : Rule 8 := ⟨1,36344967696,6,7614992,0,7,[⟨(0,1),581519483280⟩,⟨(0,2),581518496400⟩,⟨(0,3),581519352720⟩,⟨(0,4),581518365840⟩,⟨(0,7),558684792720⟩,⟨(1,2),581519485200⟩,⟨(1,7),559223830800⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,7),560885740560⟩,⟨(3,4),581519880720⟩,⟨(3,7),559309804560⟩,⟨(4,7),559241729040⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,4),36344967696,1,4⟩],[]⟩]⟩
private theorem ready136 : r136.valid (C28ChordBounds.chord 1329238137067089541503677592547622914)=true :=
  C28LongCover.complete r136 (C28ChordBounds.chord 1329238137067089541503677592547622914) (by decide +kernel) (C28LongCover.check_sound r136 (by decide +kernel))
theorem value136 : Target.{u} 8 21 4 1329238137067089541503677592547622914 1329258419940924249771053906172576166 :=
  C24LongNumeric.leaf r136 (by decide) (by decide) (by decide) ready136 (by decide +kernel) (by decide +kernel)
private def r137 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581524665360⟩,⟨(2,6),581584507920⟩,⟨(2,7),582271382880⟩,⟨(3,4),581519880720⟩,⟨(3,7),582289016160⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(4,7),582304806240⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(3,5),(3,6),1,581602726928⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready137 : r137.valid (C28ChordBounds.chord 1329238137067089541503676493035995202)=true :=
  C28LongCover.complete r137 (C28ChordBounds.chord 1329238137067089541503676493035995202) (by decide +kernel) (C28LongCover.check_sound r137 (by decide +kernel))
theorem value137 : Target.{u} 8 21 4 1329238137067089541503676493035995202 1329258419940924249771053906172576230 :=
  C24LongNumeric.leaf r137 (by decide) (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
private abbrev r138 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r111
private theorem ready138 : r138.valid (C28ChordBounds.chord 1329238137067089541494669431219159042)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready111
theorem value138 : Target.{u} 8 21 4 1329238137067089541494669431219159042 1329238137221832046486407377366286822 :=
  C24LongNumeric.leaf r138 (by decide) (by decide) (by decide) ready138 (by decide +kernel) (by decide +kernel)
theorem value139 : Target.{u} 8 21 4 1329238137376574551316014499943940098 1329238137531317056307752377371591142 :=
  C24LongNumeric.leaf r138 (by decide) (by decide) (by decide) ready138 (by decide +kernel) (by decide +kernel)
theorem value141 : Target.{u} 8 21 4 1329238137067089541494670530730786818 1329238137221832046486407927122100710 :=
  C24LongNumeric.leaf r138 (by decide) (by decide) (by decide) ready138 (by decide +kernel) (by decide +kernel)
theorem value142 : Target.{u} 8 21 4 1329238137067089541494671080486600706 1329238137221832046477401277623173606 :=
  C24LongNumeric.leaf r138 (by decide) (by decide) (by decide) ready138 (by decide +kernel) (by decide +kernel)
theorem value145 : Target.{u} 8 21 4 1329238137531317056226688133817958402 1329238137531317056235695882845290982 :=
  C24LongNumeric.leaf r138 (by decide) (by decide) (by decide) ready138 (by decide +kernel) (by decide +kernel)
private def r143 : Rule 8 := ⟨2,36344967696,8,2271490576,0,8,[⟨(0,1),581519483280⟩,⟨(1,2),581519485200⟩,⟨(1,3),560330979600⟩,⟨(1,4),581517396240⟩,⟨(1,6),580412336400⟩,⟨(1,7),559223830800⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,8),589288600080⟩,⟨(4,6),581586727440⟩,⟨(4,8),589540258320⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩],[]⟩,⟨[⟨(0,3),36344967696,0,3⟩,⟨(4,7),36344967696,4,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(0,3),(4,7),1,559796601744⟩,⟨(0,3),(6,8),1,594435982224⟩,⟨(4,7),(6,8),2,9511092171280⟩]⟩]⟩
private theorem ready143 : r143.valid (C28ChordBounds.chord 1329238137067089541503678279741341698)=true :=
  C28LongCover.complete r143 (C28ChordBounds.chord 1329238137067089541503678279741341698) (by decide +kernel) (C28LongCover.check_sound r143 (by decide +kernel))
theorem value143 : Target.{u} 8 21 4 1329238137067089541503678279741341698 1329238137221832046486408476877914598 :=
  C24LongNumeric.leaf r143 (by decide) (by decide) (by decide) ready143 (by decide +kernel) (by decide +kernel)
private abbrev r148 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r121
private theorem ready148 : r148.valid (C28ChordBounds.chord 1329238137067089541494669431223353346)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready121
theorem value148 : Target.{u} 8 21 4 1329238137067089541494669431223353346 1329238137531317056307753545606889922 :=
  C24LongNumeric.leaf r148 (by decide) (by decide) (by decide) ready148 (by decide +kernel) (by decide +kernel)
private def r149 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,3),581450417040⟩,⟨(0,5),581450286480⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),581583385680⟩,⟨(2,3),581519512080⟩,⟨(2,7),582273488400⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,5),581524795920⟩,⟨(4,7),582306911760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,7),36340642896,5,7⟩],[⟨(0,2),(1,7),2,9320453649040⟩]⟩,⟨[⟨(0,4),36340642896,0,2⟩,⟨(1,8),36340642896,5,8⟩],[⟨(0,4),(1,8),1,593079973008⟩]⟩,⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(5,8),36344967696,5,8⟩],[]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready149 : r149.valid (C28ChordBounds.chord 1329238137067089541494669431223353378)=true :=
  C28LongCover.complete r149 (C28ChordBounds.chord 1329238137067089541494669431223353378) (by decide +kernel) (C28LongCover.check_sound r149 (by decide +kernel))
theorem value149 : Target.{u} 8 21 4 1329238137067089541494669431223353378 1329238137531317056307753545606889954 :=
  C24LongNumeric.leaf r149 (by decide) (by decide) (by decide) ready149 (by decide +kernel) (by decide +kernel)
private abbrev r151 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r124
private theorem ready151 : r151.valid (C28ChordBounds.chord 1329238137067091902677910866041765890)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready124
theorem value151 : Target.{u} 8 21 4 1329238137067091902677910866041765890 1329238137531319417481986681663127974 :=
  C24LongNumeric.leaf r151 (by decide) (by decide) (by decide) ready151 (by decide +kernel) (by decide +kernel)
private abbrev r154 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r127
private theorem ready154 : r154.valid (C28ChordBounds.chord 1329238137067091902677911965553393666)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready127
theorem value154 : Target.{u} 8 21 4 1329238137067091902677911965553393666 1329238137531319417490994980429496806 :=
  C24LongNumeric.leaf r154 (by decide) (by decide) (by decide) ready154 (by decide +kernel) (by decide +kernel)
private abbrev r161 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r130
private theorem ready161 : r161.valid (C28ChordBounds.chord 1329238137067091902695925264551247874)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready130
theorem value161 : Target.{u} 8 21 4 1329238137067091902695925264551247874 1329238137376576912598336844576588262 :=
  C24LongNumeric.leaf r161 (by decide) (by decide) (by decide) ready161 (by decide +kernel) (by decide +kernel)
private abbrev r163 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r132
private theorem ready163 : r163.valid (C28ChordBounds.chord 1329238137067089541494669431220207618)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready132
theorem value163 : Target.{u} 8 21 4 1329238137067089541494669431220207618 1329238137531319417481986681664176610 :=
  C24LongNumeric.leaf r163 (by decide) (by decide) (by decide) ready163 (by decide +kernel) (by decide +kernel)
private def r164 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),559796532240⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(2,6),36344837136,4,6⟩,⟨(2,7),36344837136,4,7⟩],[⟨(2,6),(2,7),1,582548345872⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(4,6),(4,7),1,582581899792⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready164 : r164.valid (C28ChordBounds.chord 1329238137067089541494670530731835394)=true :=
  C28LongCover.complete r164 (C28ChordBounds.chord 1329238137067089541494670530731835394) (by decide +kernel) (C28LongCover.check_sound r164 (by decide +kernel))
theorem value164 : Target.{u} 8 21 4 1329238137067089541494670530731835394 1329238137531319417481987781175804386 :=
  C24LongNumeric.leaf r164 (by decide) (by decide) (by decide) ready164 (by decide +kernel) (by decide +kernel)
private abbrev r165 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r134
private theorem ready165 : r165.valid (C28ChordBounds.chord 1329238137067089541494669431220207622)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready134
theorem value165 : Target.{u} 8 21 4 1329238137067089541494669431220207622 1329238137531319417481987781175804390 :=
  C24LongNumeric.leaf r165 (by decide) (by decide) (by decide) ready165 (by decide +kernel) (by decide +kernel)
private def r166 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,2),581518496400⟩,⟨(0,3),581519352720⟩,⟨(0,4),581518365840⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581524665360⟩,⟨(2,6),581584630800⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩,⟨[⟨(5,8),36344967696,5,8⟩],[]⟩]⟩
private theorem ready166 : r166.valid (C28ChordBounds.chord 1329238137067089541503676630474948610)=true :=
  C28LongCover.complete r166 (C28ChordBounds.chord 1329238137067089541503676630474948610) (by decide +kernel) (C28LongCover.check_sound r166 (by decide +kernel))
theorem value166 : Target.{u} 8 21 4 1329238137067089541503676630474948610 1329238137531319417490994980430545382 :=
  C24LongNumeric.leaf r166 (by decide) (by decide) (by decide) ready166 (by decide +kernel) (by decide +kernel)
private abbrev r167 : Rule 8 :=
  C24Long8Cache3Imported% C26Long8Cache2 Erdos556External.TeamC26Long8.r141
private theorem ready167 : r167.valid (C28ChordBounds.chord 1329238137067089541512683829729689602)=true :=
  C24Long8Cache3Imported% C26Long8Cache2 Erdos556External.TeamC26Long8.ready141
theorem value167 : Target.{u} 8 21 4 1329238137067089541512683829729689602 1329238137531319417509009378940027366 :=
  C24LongNumeric.leaf r167 (by decide) (by decide) (by decide) ready167 (by decide +kernel) (by decide +kernel)
theorem value511 : Target.{u} 8 21 4 1329238137067089541512683829731786754 1329258419940921888623840856053645730 :=
  C24LongNumeric.leaf r167 (by decide) (by decide) (by decide) ready167 (by decide +kernel) (by decide +kernel)
private abbrev r168 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r136
private theorem ready168 : r168.valid (C28ChordBounds.chord 1329238137067089541494669431227547650)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready136
theorem value168 : Target.{u} 8 21 4 1329238137067089541494669431227547650 1329238137221832046432365281363100070 :=
  C24LongNumeric.leaf r168 (by decide) (by decide) (by decide) ready168 (by decide +kernel) (by decide +kernel)
private def r169 : Rule 8 := ⟨1,36344967696,5,550211,3,8,[⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(3,8),589290689040⟩,⟨(4,5),581524795920⟩,⟨(4,8),589537044240⟩,⟨(5,6),581587710480⟩,⟨(5,8),589860975120⟩,⟨(6,8),590107330320⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩]⟩
private theorem ready169 : r169.valid (C28ChordBounds.chord 1329238137067091902677910866050154498)=true :=
  C28LongCover.complete r169 (C28ChordBounds.chord 1329238137067091902677910866050154498) (by decide +kernel) (C28LongCover.check_sound r169 (by decide +kernel))
theorem value169 : Target.{u} 8 21 4 1329238137067091902677910866050154498 1329238137221834407615606716185706918 :=
  C24LongNumeric.leaf r169 (by decide) (by decide) (by decide) ready169 (by decide +kernel) (by decide +kernel)
private abbrev r170 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r137
private theorem ready170 : r170.valid (C28ChordBounds.chord 1329238137376574551316014499952328706)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready137
theorem value170 : Target.{u} 8 21 4 1329238137376574551316014499952328706 1329238137531319417436951784910487974 :=
  C24LongNumeric.leaf r170 (by decide) (by decide) (by decide) ready170 (by decide +kernel) (by decide +kernel)
private abbrev r171 : Rule 8 :=
  C24Long8Cache3Imported% C26Long8Cache2 Erdos556External.TeamC26Long8.r147
private theorem ready171 : r171.valid (C28ChordBounds.chord 1329238137067089541566727025265475586)=true :=
  C24Long8Cache3Imported% C26Long8Cache2 Erdos556External.TeamC26Long8.ready147
theorem value171 : Target.{u} 8 21 4 1329238137067089541566727025265475586 1329238137531319417509008829192602022 :=
  C24LongNumeric.leaf r171 (by decide) (by decide) (by decide) ready171 (by decide +kernel) (by decide +kernel)
private def r172 : Rule 8 := ⟨1,36344967696,5,410128,0,6,[⟨(0,1),581519483280⟩,⟨(0,2),563805098640⟩,⟨(0,4),563202118800⟩,⟨(0,6),580126004880⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),580412336400⟩,⟨(2,4),563867903760⟩,⟨(2,6),563805234960⟩,⟨(4,6),563872081680⟩],[]⟩
private theorem ready172 : r172.valid (C28ChordBounds.chord 1329238137067089541566727575021289474)=true :=
  C28LongCover.complete r172 (C28ChordBounds.chord 1329238137067089541566727575021289474) (by decide +kernel) (C28LongCover.check_sound r172 (by decide +kernel))
theorem value172 : Target.{u} 8 21 4 1329238137067089541566727575021289474 1329238137531319417509009378948415910 :=
  C24LongNumeric.leaf r172 (by decide) (by decide) (by decide) ready172 (by decide +kernel) (by decide +kernel)
private def r173 : Rule 8 := ⟨1,36344967696,6,8873283,3,8,[⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,8),589288314720⟩,⟨(4,5),581524795920⟩,⟨(4,8),589537044240⟩,⟨(5,6),581587710480⟩,⟨(5,8),589823088480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,5),(4,6),2,9305656472080⟩,⟨(3,5),(4,7),1,582577893904⟩,⟨(4,6),(4,7),1,582581899792⟩]⟩,⟨[⟨(3,7),36257875296,4,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(3,7),(6,8),2,9511091065360⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready173 : r173.valid (C28ChordBounds.chord 1329238137067089541494669431227547714)=true :=
  C28LongCover.complete r173 (C28ChordBounds.chord 1329238137067089541494669431227547714) (by decide +kernel) (C28LongCover.check_sound r173 (by decide +kernel))
theorem value173 : Target.{u} 8 21 4 1329238137067089541494669431227547714 1329238137531319417509009378948415974 :=
  C24LongNumeric.leaf r173 (by decide) (by decide) (by decide) ready173 (by decide +kernel) (by decide +kernel)
private abbrev r174 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r139
private theorem ready174 : r174.valid (C28ChordBounds.chord 1329258419476693193165093378470445058)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready139
theorem value174 : Target.{u} 8 21 4 1329258419476693193165093378470445058 1329258419940920707996191341620232678 :=
  C24LongNumeric.leaf r174 (by decide) (by decide) (by decide) ready174 (by decide +kernel) (by decide +kernel)
theorem value605 : Target.{u} 8 21 4 1329258419476693193165093378470445066 1329258419631435698174845104655958510 :=
  C24LongNumeric.leaf r174 (by decide) (by decide) (by decide) ready174 (by decide +kernel) (by decide +kernel)
theorem value637 : Target.{u} 8 21 4 1329258419476693193165094477982072842 1329258419631435698174846204167586286 :=
  C24LongNumeric.leaf r174 (by decide) (by decide) (by decide) ready174 (by decide +kernel) (by decide +kernel)
private def r175 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),577559089680⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(2,6),36344837136,4,6⟩,⟨(2,7),36344837136,4,7⟩,⟨(4,7),36344967696,4,7⟩],[⟨(2,6),(2,7),1,582548345872⟩,⟨(2,6),(4,7),1,582577721872⟩,⟨(2,7),(4,7),1,576945885712⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready175 : r175.valid (C28ChordBounds.chord 1329258419476693193165093378471493634)=true :=
  C28LongCover.complete r175 (C28ChordBounds.chord 1329258419476693193165093378471493634) (by decide +kernel) (C28LongCover.check_sound r175 (by decide +kernel))
theorem value175 : Target.{u} 8 21 4 1329258419476693193165093378471493634 1329258419940920707996191341621281254 :=
  C24LongNumeric.leaf r175 (by decide) (by decide) (by decide) ready175 (by decide +kernel) (by decide +kernel)
private abbrev r176 : Rule 8 :=
  C24Long8Cache3Imported% C26Long8Cache2 Erdos556External.TeamC26Long8.r150
private theorem ready176 : r176.valid (C28ChordBounds.chord 1329258419476693193165093928226258946)=true :=
  C24Long8Cache3Imported% C26Long8Cache2 Erdos556External.TeamC26Long8.ready150
theorem value176 : Target.{u} 8 21 4 1329258419476693193165093928226258946 1329258419940920707996191891377095142 :=
  C24LongNumeric.leaf r176 (by decide) (by decide) (by decide) ready176 (by decide +kernel) (by decide +kernel)
private abbrev r177 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r140
private theorem ready177 : r177.valid (C28ChordBounds.chord 1329258419476695554348334813293051906)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready140
theorem value177 : Target.{u} 8 21 4 1329258419476695554348334813293051906 1329258419940923069179433326199701990 :=
  C24LongNumeric.leaf r177 (by decide) (by decide) (by decide) ready177 (by decide +kernel) (by decide +kernel)
private abbrev r178 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r141
private theorem ready178 : r178.valid (C28ChordBounds.chord 1329238137067090722086290148630462466)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready141
theorem value178 : Target.{u} 8 21 4 1329238137067090722086290148630462466 1329258419786181744851374309985485254 :=
  C24LongNumeric.leaf r178 (by decide) (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
theorem value210 : Target.{u} 8 21 4 1329238137067095444452773018275676162 1329258419476701457378497712396960230 :=
  C24LongNumeric.leaf r178 (by decide) (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
theorem value331 : Target.{u} 8 21 4 1329238137067090722086290148630462482 1329258419940928972110514765722550742 :=
  C24LongNumeric.leaf r178 (by decide) (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
theorem value409 : Target.{u} 8 21 4 1329238137067090722086290423508369410 1329258419940924249680981707456774614 :=
  C24LongNumeric.leaf r178 (by decide) (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
theorem value428 : Target.{u} 8 21 4 1329238137067090722086290492227846146 1329258419476701457306440393243754998 :=
  C24LongNumeric.leaf r178 (by decide) (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
private abbrev r179 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r143
private theorem ready179 : r179.valid (C28ChordBounds.chord 1329238137221833226996962682992852994)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready143
theorem value179 : Target.{u} 8 21 4 1329238137221833226996962682992852994 1329258419940924249762046844347875782 :=
  C24LongNumeric.leaf r179 (by decide) (by decide) (by decide) ready179 (by decide +kernel) (by decide +kernel)
private abbrev r180 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r142
private theorem ready180 : r180.valid (C28ChordBounds.chord 1329238137067090722095297347885203458)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready142
theorem value180 : Target.{u} 8 21 4 1329238137067090722095297347885203458 1329258419940924249771054043602616774 :=
  C24LongNumeric.leaf r180 (by decide) (by decide) (by decide) ready180 (by decide +kernel) (by decide +kernel)
theorem value338 : Target.{u} 8 21 4 1329238137067090722095297347885203474 1329258419940928972137536913242587638 :=
  C24LongNumeric.leaf r180 (by decide) (by decide) (by decide) ready180 (by decide +kernel) (by decide +kernel)
private def r181 : Rule 8 := ⟨1,36344967696,6,8873283,3,8,[⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,6),581585621520⟩,⟨(3,7),582291444240⟩,⟨(3,8),589254911760⟩,⟨(4,5),581524795920⟩,⟨(4,8),589537044240⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(5,8),589789685520⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(4,6),(4,7),1,582581899792⟩]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready181 : r181.valid (C28ChordBounds.chord 1329238137067090722086290148638851074)=true :=
  C28LongCover.complete r181 (C28ChordBounds.chord 1329238137067090722086290148638851074) (by decide +kernel) (C28LongCover.check_sound r181 (by decide +kernel))
theorem value181 : Target.{u} 8 21 4 1329238137067090722086290148638851074 1329258419940924249771054043611005382 :=
  C24LongNumeric.leaf r181 (by decide) (by decide) (by decide) ready181 (by decide +kernel) (by decide +kernel)
theorem value211 : Target.{u} 8 21 4 1329238137067095444452773018284064770 1329258419476701457378497712405348838 :=
  C24LongNumeric.leaf r181 (by decide) (by decide) (by decide) ready181 (by decide +kernel) (by decide +kernel)
private def r182 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,3),581503695120⟩,⟨(1,4),581517396240⟩,⟨(1,5),581501606160⟩,⟨(1,6),581583385680⟩,⟨(1,7),582255593040⟩,⟨(3,4),581519880720⟩,⟨(3,5),581504152080⟩,⟨(3,6),581585621520⟩,⟨(3,7),582291444240⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(6,7),582342685200⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(4,6),(4,7),1,582581899792⟩]⟩]⟩
private theorem ready182 : r182.valid (C28ChordBounds.chord 1329238137067090722086290148630462498)=true :=
  C28LongCover.complete r182 (C28ChordBounds.chord 1329238137067090722086290148630462498) (by decide +kernel) (C28LongCover.check_sound r182 (by decide +kernel))
theorem value182 : Target.{u} 8 21 4 1329238137067090722086290148630462498 1329258419940924249771054043611005414 :=
  C24LongNumeric.leaf r182 (by decide) (by decide) (by decide) ready182 (by decide +kernel) (by decide +kernel)
private def r183 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,4),581517259920⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),581584634640⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586723600⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,3),(1,3),1,581517288336⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩,⟨[⟨(5,8),36344967696,5,8⟩],[]⟩]⟩
private theorem ready183 : r183.valid (C28ChordBounds.chord 1329238137067089541494669431219683330)=true :=
  C28LongCover.complete r183 (C28ChordBounds.chord 1329238137067089541494669431219683330) (by decide +kernel) (C28LongCover.check_sound r183 (by decide +kernel))
theorem value183 : Target.{u} 8 21 4 1329238137067089541494669431219683330 1329238137531317056325767325651042790 :=
  C24LongNumeric.leaf r183 (by decide) (by decide) (by decide) ready183 (by decide +kernel) (by decide +kernel)
private def r184 : Rule 8 := ⟨1,36344967696,5,484402,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,6),581584634640⟩,⟨(2,7),577558102800⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),577559089680⟩,⟨(4,6),581586723600⟩,⟨(4,7),577560191760⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready184 : r184.valid (C28ChordBounds.chord 1329258419476693193165093378470969346)=true :=
  C28LongCover.complete r184 (C28ChordBounds.chord 1329258419476693193165093378470969346) (by decide +kernel) (C28LongCover.check_sound r184 (by decide +kernel))
theorem value184 : Target.{u} 8 21 4 1329258419476693193165093378470969346 1329258419940920707996191272902328806 :=
  C24LongNumeric.leaf r184 (by decide) (by decide) (by decide) ready184 (by decide +kernel) (by decide +kernel)
private abbrev r185 : Rule 8 :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r145
private theorem ready185 : r185.valid (C28ChordBounds.chord 1329238137067089541494669499939160066)=true :=
  C24Long8Cache3Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready145
theorem value185 : Target.{u} 8 21 4 1329238137067089541494669499939160066 1329258419940920707996191341621805542 :=
  C24LongNumeric.leaf r185 (by decide) (by decide) (by decide) ready185 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC24Long8
