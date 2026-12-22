module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 112. -/
namespace Erdos556External.Even47ProfileData112

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<447 then
    if s<223 then
      if s<111 then
        if s<55 then
          if s<27 then
            if s<13 then
              if s<6 then
                if s<3 then
                  if s<1 then
                    0
                  else
                    0+1*(s-1)
                else
                  if s<4 then
                    3
                  else
                    6+4*(s-4)
              else
                if s<9 then
                  if s<7 then
                    15
                  else
                    21+7*(s-7)
                else
                  if s<11 then
                    36+9*(s-9)
                  else
                    55+11*(s-11)
            else
              if s<20 then
                if s<16 then
                  if s<14 then
                    78
                  else
                    91+14*(s-14)
                else
                  if s<18 then
                    120+16*(s-16)
                  else
                    153+18*(s-18)
              else
                if s<23 then
                  if s<21 then
                    190
                  else
                    210+21*(s-21)
                else
                  if s<25 then
                    253+23*(s-23)
                  else
                    300+25*(s-25)
          else
            if s<41 then
              if s<34 then
                if s<30 then
                  if s<28 then
                    351
                  else
                    378+28*(s-28)
                else
                  if s<32 then
                    435+30*(s-30)
                  else
                    496+32*(s-32)
              else
                if s<37 then
                  if s<35 then
                    561
                  else
                    595+35*(s-35)
                else
                  if s<39 then
                    666+37*(s-37)
                  else
                    741+39*(s-39)
            else
              if s<48 then
                if s<44 then
                  if s<42 then
                    820
                  else
                    861+42*(s-42)
                else
                  if s<46 then
                    946+44*(s-44)
                  else
                    1035+46*(s-46)
              else
                if s<51 then
                  if s<49 then
                    1128
                  else
                    1176+49*(s-49)
                else
                  if s<53 then
                    1275+51*(s-51)
                  else
                    1378+53*(s-53)
        else
          if s<83 then
            if s<69 then
              if s<62 then
                if s<58 then
                  if s<56 then
                    1485
                  else
                    1540+56*(s-56)
                else
                  if s<60 then
                    1653+58*(s-58)
                  else
                    1770+60*(s-60)
              else
                if s<65 then
                  if s<63 then
                    1891
                  else
                    1953+63*(s-63)
                else
                  if s<67 then
                    2080+65*(s-65)
                  else
                    2211+67*(s-67)
            else
              if s<76 then
                if s<72 then
                  if s<70 then
                    2346
                  else
                    2415+70*(s-70)
                else
                  if s<74 then
                    2556+72*(s-72)
                  else
                    2701+74*(s-74)
              else
                if s<79 then
                  if s<77 then
                    2850
                  else
                    2926+77*(s-77)
                else
                  if s<81 then
                    3081+79*(s-79)
                  else
                    3240+81*(s-81)
          else
            if s<97 then
              if s<90 then
                if s<86 then
                  if s<84 then
                    3403
                  else
                    3486+84*(s-84)
                else
                  if s<88 then
                    3655+86*(s-86)
                  else
                    3828+88*(s-88)
              else
                if s<93 then
                  if s<91 then
                    4005
                  else
                    4095+91*(s-91)
                else
                  if s<95 then
                    4278+93*(s-93)
                  else
                    4465+95*(s-95)
            else
              if s<104 then
                if s<100 then
                  if s<98 then
                    4656
                  else
                    4753+98*(s-98)
                else
                  if s<102 then
                    4950+100*(s-100)
                  else
                    5151+102*(s-102)
              else
                if s<107 then
                  if s<105 then
                    5356
                  else
                    5460+105*(s-105)
                else
                  if s<109 then
                    5671+107*(s-107)
                  else
                    5886+109*(s-109)
      else
        if s<167 then
          if s<139 then
            if s<125 then
              if s<118 then
                if s<114 then
                  if s<112 then
                    6105
                  else
                    6216+112*(s-112)
                else
                  if s<116 then
                    6441+114*(s-114)
                  else
                    6670+116*(s-116)
              else
                if s<121 then
                  if s<119 then
                    6903
                  else
                    7021+119*(s-119)
                else
                  if s<123 then
                    7260+121*(s-121)
                  else
                    7503+123*(s-123)
            else
              if s<132 then
                if s<128 then
                  if s<126 then
                    7750
                  else
                    7875+126*(s-126)
                else
                  if s<130 then
                    8128+128*(s-128)
                  else
                    8385+130*(s-130)
              else
                if s<135 then
                  if s<133 then
                    8646
                  else
                    8778+133*(s-133)
                else
                  if s<137 then
                    9045+135*(s-135)
                  else
                    9316+137*(s-137)
          else
            if s<153 then
              if s<146 then
                if s<142 then
                  if s<140 then
                    9591
                  else
                    9730+140*(s-140)
                else
                  if s<144 then
                    10011+142*(s-142)
                  else
                    10296+144*(s-144)
              else
                if s<149 then
                  if s<147 then
                    10585
                  else
                    10731+147*(s-147)
                else
                  if s<151 then
                    11026+149*(s-149)
                  else
                    11325+151*(s-151)
            else
              if s<160 then
                if s<156 then
                  if s<154 then
                    11628
                  else
                    11781+154*(s-154)
                else
                  if s<158 then
                    12090+156*(s-156)
                  else
                    12403+158*(s-158)
              else
                if s<163 then
                  if s<161 then
                    12720
                  else
                    12880+161*(s-161)
                else
                  if s<165 then
                    13203+163*(s-163)
                  else
                    13530+165*(s-165)
        else
          if s<195 then
            if s<181 then
              if s<174 then
                if s<170 then
                  if s<168 then
                    13861
                  else
                    14028+168*(s-168)
                else
                  if s<172 then
                    14365+170*(s-170)
                  else
                    14706+172*(s-172)
              else
                if s<177 then
                  if s<175 then
                    15051
                  else
                    15225+175*(s-175)
                else
                  if s<179 then
                    15576+177*(s-177)
                  else
                    15931+179*(s-179)
            else
              if s<188 then
                if s<184 then
                  if s<182 then
                    16290
                  else
                    16471+182*(s-182)
                else
                  if s<186 then
                    16836+184*(s-184)
                  else
                    17205+186*(s-186)
              else
                if s<191 then
                  if s<189 then
                    17578
                  else
                    17766+189*(s-189)
                else
                  if s<193 then
                    18145+191*(s-191)
                  else
                    18528+193*(s-193)
          else
            if s<209 then
              if s<202 then
                if s<198 then
                  if s<196 then
                    18915
                  else
                    19110+196*(s-196)
                else
                  if s<200 then
                    19503+198*(s-198)
                  else
                    19900+200*(s-200)
              else
                if s<205 then
                  if s<203 then
                    20301
                  else
                    20503+203*(s-203)
                else
                  if s<207 then
                    20910+205*(s-205)
                  else
                    21321+207*(s-207)
            else
              if s<216 then
                if s<212 then
                  if s<210 then
                    21736
                  else
                    21945+210*(s-210)
                else
                  if s<214 then
                    22366+212*(s-212)
                  else
                    22791+214*(s-214)
              else
                if s<219 then
                  if s<217 then
                    23220
                  else
                    23436+217*(s-217)
                else
                  if s<221 then
                    23871+219*(s-219)
                  else
                    24310+221*(s-221)
    else
      if s<335 then
        if s<279 then
          if s<251 then
            if s<237 then
              if s<230 then
                if s<226 then
                  if s<224 then
                    24753
                  else
                    24754+2*(s-224)
                else
                  if s<228 then
                    24759+4*(s-226)
                  else
                    24768+6*(s-228)
              else
                if s<233 then
                  if s<231 then
                    24781
                  else
                    24789+9*(s-231)
                else
                  if s<235 then
                    24808+11*(s-233)
                  else
                    24831+13*(s-235)
            else
              if s<244 then
                if s<240 then
                  if s<238 then
                    24858
                  else
                    24873+16*(s-238)
                else
                  if s<242 then
                    24906+18*(s-240)
                  else
                    24943+20*(s-242)
              else
                if s<247 then
                  if s<245 then
                    24984
                  else
                    25006+23*(s-245)
                else
                  if s<249 then
                    25053+25*(s-247)
                  else
                    25104+27*(s-249)
          else
            if s<265 then
              if s<258 then
                if s<254 then
                  if s<252 then
                    25159
                  else
                    25188+30*(s-252)
                else
                  if s<256 then
                    25249+32*(s-254)
                  else
                    25314+34*(s-256)
              else
                if s<261 then
                  if s<259 then
                    25383
                  else
                    25419+37*(s-259)
                else
                  if s<263 then
                    25494+39*(s-261)
                  else
                    25573+41*(s-263)
            else
              if s<272 then
                if s<268 then
                  if s<266 then
                    25656
                  else
                    25699+44*(s-266)
                else
                  if s<270 then
                    25788+46*(s-268)
                  else
                    25881+48*(s-270)
              else
                if s<275 then
                  if s<273 then
                    25978
                  else
                    26028+51*(s-273)
                else
                  if s<277 then
                    26131+53*(s-275)
                  else
                    26238+55*(s-277)
        else
          if s<307 then
            if s<293 then
              if s<286 then
                if s<282 then
                  if s<280 then
                    26349
                  else
                    26406+58*(s-280)
                else
                  if s<284 then
                    26523+60*(s-282)
                  else
                    26644+62*(s-284)
              else
                if s<289 then
                  if s<287 then
                    26769
                  else
                    26833+65*(s-287)
                else
                  if s<291 then
                    26964+67*(s-289)
                  else
                    27099+69*(s-291)
            else
              if s<300 then
                if s<296 then
                  if s<294 then
                    27238
                  else
                    27309+72*(s-294)
                else
                  if s<298 then
                    27454+74*(s-296)
                  else
                    27603+76*(s-298)
              else
                if s<303 then
                  if s<301 then
                    27756
                  else
                    27834+79*(s-301)
                else
                  if s<305 then
                    27993+81*(s-303)
                  else
                    28156+83*(s-305)
          else
            if s<321 then
              if s<314 then
                if s<310 then
                  if s<308 then
                    28323
                  else
                    28408+86*(s-308)
                else
                  if s<312 then
                    28581+88*(s-310)
                  else
                    28758+90*(s-312)
              else
                if s<317 then
                  if s<315 then
                    28939
                  else
                    29031+93*(s-315)
                else
                  if s<319 then
                    29218+95*(s-317)
                  else
                    29409+97*(s-319)
            else
              if s<328 then
                if s<324 then
                  if s<322 then
                    29604
                  else
                    29703+100*(s-322)
                else
                  if s<326 then
                    29904+102*(s-324)
                  else
                    30109+104*(s-326)
              else
                if s<331 then
                  if s<329 then
                    30318
                  else
                    30424+107*(s-329)
                else
                  if s<333 then
                    30639+109*(s-331)
                  else
                    30858+111*(s-333)
      else
        if s<391 then
          if s<363 then
            if s<349 then
              if s<342 then
                if s<338 then
                  if s<336 then
                    31081
                  else
                    31194+114*(s-336)
                else
                  if s<340 then
                    31423+116*(s-338)
                  else
                    31656+118*(s-340)
              else
                if s<345 then
                  if s<343 then
                    31893
                  else
                    32013+121*(s-343)
                else
                  if s<347 then
                    32256+123*(s-345)
                  else
                    32503+125*(s-347)
            else
              if s<356 then
                if s<352 then
                  if s<350 then
                    32754
                  else
                    32881+128*(s-350)
                else
                  if s<354 then
                    33138+130*(s-352)
                  else
                    33399+132*(s-354)
              else
                if s<359 then
                  if s<357 then
                    33664
                  else
                    33798+135*(s-357)
                else
                  if s<361 then
                    34069+137*(s-359)
                  else
                    34344+139*(s-361)
          else
            if s<377 then
              if s<370 then
                if s<366 then
                  if s<364 then
                    34623
                  else
                    34764+142*(s-364)
                else
                  if s<368 then
                    35049+144*(s-366)
                  else
                    35338+146*(s-368)
              else
                if s<373 then
                  if s<371 then
                    35631
                  else
                    35779+149*(s-371)
                else
                  if s<375 then
                    36078+151*(s-373)
                  else
                    36381+153*(s-375)
            else
              if s<384 then
                if s<380 then
                  if s<378 then
                    36688
                  else
                    36843+156*(s-378)
                else
                  if s<382 then
                    37156+158*(s-380)
                  else
                    37473+160*(s-382)
              else
                if s<387 then
                  if s<385 then
                    37794
                  else
                    37956+163*(s-385)
                else
                  if s<389 then
                    38283+165*(s-387)
                  else
                    38614+167*(s-389)
        else
          if s<419 then
            if s<405 then
              if s<398 then
                if s<394 then
                  if s<392 then
                    38949
                  else
                    39118+170*(s-392)
                else
                  if s<396 then
                    39459+172*(s-394)
                  else
                    39804+174*(s-396)
              else
                if s<401 then
                  if s<399 then
                    40153
                  else
                    40329+177*(s-399)
                else
                  if s<403 then
                    40684+179*(s-401)
                  else
                    41043+181*(s-403)
            else
              if s<412 then
                if s<408 then
                  if s<406 then
                    41406
                  else
                    41589+184*(s-406)
                else
                  if s<410 then
                    41958+186*(s-408)
                  else
                    42331+188*(s-410)
              else
                if s<415 then
                  if s<413 then
                    42708
                  else
                    42898+191*(s-413)
                else
                  if s<417 then
                    43281+193*(s-415)
                  else
                    43668+195*(s-417)
          else
            if s<433 then
              if s<426 then
                if s<422 then
                  if s<420 then
                    44059
                  else
                    44256+198*(s-420)
                else
                  if s<424 then
                    44653+200*(s-422)
                  else
                    45054+202*(s-424)
              else
                if s<429 then
                  if s<427 then
                    45459
                  else
                    45663+205*(s-427)
                else
                  if s<431 then
                    46074+207*(s-429)
                  else
                    46489+209*(s-431)
            else
              if s<440 then
                if s<436 then
                  if s<434 then
                    46908
                  else
                    47119+212*(s-434)
                else
                  if s<438 then
                    47544+214*(s-436)
                  else
                    47973+216*(s-438)
              else
                if s<443 then
                  if s<441 then
                    48406
                  else
                    48624+219*(s-441)
                else
                  if s<445 then
                    49063+221*(s-443)
                  else
                    49506+223*(s-445)
  else
    if s<670 then
      if s<558 then
        if s<502 then
          if s<474 then
            if s<460 then
              if s<453 then
                if s<450 then
                  if s<448 then
                    49857
                  else
                    49974+118*(s-448)
                else
                  50210+118*(s-450)
              else
                if s<456 then
                  50565+119*(s-453)
                else
                  50922+120*(s-456)
            else
              if s<467 then
                if s<463 then
                  51402+121*(s-460)
                else
                  if s<465 then
                    51765+121*(s-463)
                  else
                    52008+122*(s-465)
              else
                if s<470 then
                  if s<468 then
                    52252
                  else
                    52374+123*(s-468)
                else
                  if s<472 then
                    52620+123*(s-470)
                  else
                    52866+124*(s-472)
          else
            if s<488 then
              if s<481 then
                if s<477 then
                  53114+124*(s-474)
                else
                  53487+125*(s-477)
              else
                if s<484 then
                  53988+126*(s-481)
                else
                  54366+127*(s-484)
            else
              if s<495 then
                if s<491 then
                  54874+128*(s-488)
                else
                  if s<493 then
                    55258+128*(s-491)
                  else
                    55515+129*(s-493)
              else
                if s<498 then
                  if s<496 then
                    55773
                  else
                    55902+130*(s-496)
                else
                  if s<500 then
                    56162+130*(s-498)
                  else
                    56422+131*(s-500)
        else
          if s<530 then
            if s<516 then
              if s<509 then
                if s<505 then
                  56684+131*(s-502)
                else
                  57078+132*(s-505)
              else
                if s<512 then
                  57607+133*(s-509)
                else
                  58006+134*(s-512)
            else
              if s<523 then
                if s<519 then
                  58542+135*(s-516)
                else
                  if s<521 then
                    58947+135*(s-519)
                  else
                    59218+136*(s-521)
              else
                if s<526 then
                  if s<524 then
                    59490
                  else
                    59626+137*(s-524)
                else
                  if s<528 then
                    59900+137*(s-526)
                  else
                    60174+138*(s-528)
          else
            if s<544 then
              if s<537 then
                if s<533 then
                  60450+138*(s-530)
                else
                  60865+139*(s-533)
              else
                if s<540 then
                  61422+140*(s-537)
                else
                  61842+141*(s-540)
            else
              if s<551 then
                if s<547 then
                  62406+142*(s-544)
                else
                  if s<549 then
                    62832+142*(s-547)
                  else
                    63117+143*(s-549)
              else
                if s<554 then
                  if s<552 then
                    63403
                  else
                    63546+144*(s-552)
                else
                  if s<556 then
                    63834+144*(s-554)
                  else
                    64122+145*(s-556)
      else
        if s<614 then
          if s<586 then
            if s<572 then
              if s<565 then
                if s<561 then
                  64412+145*(s-558)
                else
                  64848+146*(s-561)
              else
                if s<568 then
                  65433+147*(s-565)
                else
                  65874+148*(s-568)
            else
              if s<579 then
                if s<575 then
                  66466+149*(s-572)
                else
                  if s<577 then
                    66913+149*(s-575)
                  else
                    67212+150*(s-577)
              else
                if s<582 then
                  if s<580 then
                    67512
                  else
                    67662+151*(s-580)
                else
                  if s<584 then
                    67964+151*(s-582)
                  else
                    68266+152*(s-584)
          else
            if s<600 then
              if s<593 then
                if s<589 then
                  68570+152*(s-586)
                else
                  69027+153*(s-589)
              else
                if s<596 then
                  69640+154*(s-593)
                else
                  70102+155*(s-596)
            else
              if s<607 then
                if s<603 then
                  70722+156*(s-600)
                else
                  if s<605 then
                    71190+156*(s-603)
                  else
                    71503+157*(s-605)
              else
                if s<610 then
                  if s<608 then
                    71817
                  else
                    71974+158*(s-608)
                else
                  if s<612 then
                    72290+158*(s-610)
                  else
                    72606+159*(s-612)
        else
          if s<642 then
            if s<628 then
              if s<621 then
                if s<617 then
                  72924+159*(s-614)
                else
                  73402+160*(s-617)
              else
                if s<624 then
                  74043+161*(s-621)
                else
                  74526+162*(s-624)
            else
              if s<635 then
                if s<631 then
                  75174+163*(s-628)
                else
                  if s<633 then
                    75663+163*(s-631)
                  else
                    75990+164*(s-633)
              else
                if s<638 then
                  if s<636 then
                    76318
                  else
                    76482+165*(s-636)
                else
                  if s<640 then
                    76812+165*(s-638)
                  else
                    77142+166*(s-640)
          else
            if s<656 then
              if s<649 then
                if s<645 then
                  77474+166*(s-642)
                else
                  77973+167*(s-645)
              else
                if s<652 then
                  78642+168*(s-649)
                else
                  79146+169*(s-652)
            else
              if s<663 then
                if s<659 then
                  79822+170*(s-656)
                else
                  if s<661 then
                    80332+170*(s-659)
                  else
                    80673+171*(s-661)
              else
                if s<666 then
                  if s<664 then
                    81015
                  else
                    81186+172*(s-664)
                else
                  if s<668 then
                    81530+172*(s-666)
                  else
                    81874+173*(s-668)
    else
      if s<782 then
        if s<726 then
          if s<698 then
            if s<684 then
              if s<677 then
                if s<673 then
                  82220+173*(s-670)
                else
                  82740+174*(s-673)
              else
                if s<680 then
                  83437+175*(s-677)
                else
                  83962+176*(s-680)
            else
              if s<691 then
                if s<687 then
                  84666+177*(s-684)
                else
                  if s<689 then
                    85197+177*(s-687)
                  else
                    85552+178*(s-689)
              else
                if s<694 then
                  if s<692 then
                    85908
                  else
                    86086+179*(s-692)
                else
                  if s<696 then
                    86444+179*(s-694)
                  else
                    86802+180*(s-696)
          else
            if s<712 then
              if s<705 then
                if s<701 then
                  87162+180*(s-698)
                else
                  87703+181*(s-701)
              else
                if s<708 then
                  88428+182*(s-705)
                else
                  88974+183*(s-708)
            else
              if s<719 then
                if s<715 then
                  89706+184*(s-712)
                else
                  if s<717 then
                    90258+184*(s-715)
                  else
                    90627+185*(s-717)
              else
                if s<722 then
                  if s<720 then
                    90997
                  else
                    91182+186*(s-720)
                else
                  if s<724 then
                    91554+186*(s-722)
                  else
                    91926+187*(s-724)
        else
          if s<754 then
            if s<740 then
              if s<733 then
                if s<729 then
                  92300+187*(s-726)
                else
                  92862+188*(s-729)
              else
                if s<736 then
                  93615+189*(s-733)
                else
                  94182+190*(s-736)
            else
              if s<747 then
                if s<743 then
                  94942+191*(s-740)
                else
                  if s<745 then
                    95515+191*(s-743)
                  else
                    95898+192*(s-745)
              else
                if s<750 then
                  if s<748 then
                    96282
                  else
                    96474+193*(s-748)
                else
                  if s<752 then
                    96860+193*(s-750)
                  else
                    97246+194*(s-752)
          else
            if s<768 then
              if s<761 then
                if s<757 then
                  97634+194*(s-754)
                else
                  98217+195*(s-757)
              else
                if s<764 then
                  98998+196*(s-761)
                else
                  99586+197*(s-764)
            else
              if s<775 then
                if s<771 then
                  if s<769 then
                    100374
                  else
                    100572+215*(s-769)
                else
                  101006+220*(s-771)
              else
                if s<778 then
                  if s<776 then
                    101886
                  else
                    102106+221*(s-776)
                else
                  if s<780 then
                    102548+221*(s-778)
                  else
                    102991+221*(s-780)
      else
        if s<838 then
          if s<810 then
            if s<796 then
              if s<789 then
                if s<785 then
                  103434+222*(s-782)
                else
                  104101+223*(s-785)
              else
                if s<792 then
                  if s<790 then
                    104994
                  else
                    105217+224*(s-790)
                else
                  if s<794 then
                    105665+225*(s-792)
                  else
                    106114+225*(s-794)
            else
              if s<803 then
                if s<799 then
                  if s<797 then
                    106564
                  else
                    106789+226*(s-797)
                else
                  107241+226*(s-799)
              else
                if s<806 then
                  108146+227*(s-803)
                else
                  108827+228*(s-806)
          else
            if s<824 then
              if s<817 then
                if s<813 then
                  if s<811 then
                    109739
                  else
                    109968+228*(s-811)
                else
                  if s<815 then
                    110425+230*(s-813)
                  else
                    110884+230*(s-815)
              else
                if s<820 then
                  111344+230*(s-817)
                else
                  if s<822 then
                    112035+230*(s-820)
                  else
                    112496+232*(s-822)
            else
              if s<831 then
                if s<827 then
                  112959+232*(s-824)
                else
                  if s<829 then
                    113655+232*(s-827)
                  else
                    114120+233*(s-829)
              else
                if s<834 then
                  if s<832 then
                    114586
                  else
                    114819+234*(s-832)
                else
                  if s<836 then
                    115287+234*(s-834)
                  else
                    115755+235*(s-836)
        else
          if s<866 then
            if s<852 then
              if s<845 then
                if s<841 then
                  116224+235*(s-838)
                else
                  if s<843 then
                    116930+235*(s-841)
                  else
                    117401+236*(s-843)
              else
                if s<848 then
                  if s<846 then
                    117874
                  else
                    118110+237*(s-846)
                else
                  if s<850 then
                    118584+237*(s-848)
                  else
                    119059+237*(s-850)
            else
              if s<859 then
                if s<855 then
                  if s<853 then
                    119534
                  else
                    119772+239*(s-853)
                else
                  120249+239*(s-855)
              else
                if s<862 then
                  121206+240*(s-859)
                else
                  if s<864 then
                    121926+240*(s-862)
                  else
                    122407+241*(s-864)
          else
            if s<880 then
              if s<873 then
                if s<869 then
                  if s<867 then
                    122889
                  else
                    123130+242*(s-867)
                else
                  if s<871 then
                    123614+242*(s-869)
                  else
                    124098+243*(s-871)
              else
                if s<876 then
                  if s<874 then
                    124583
                  else
                    124826+244*(s-874)
                else
                  if s<878 then
                    125313+244*(s-876)
                  else
                    125800+245*(s-878)
            else
              if s<887 then
                if s<883 then
                  if s<881 then
                    126289
                  else
                    126534+244*(s-881)
                else
                  if s<885 then
                    127023+246*(s-883)
                  else
                    127514+246*(s-885)
              else
                if s<890 then
                  128006+246*(s-887)
                else
                  128745+247*(s-890)

private theorem slice_0 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 894 32 (row 112 values) 27=true := by decide +kernel

private theorem rows : (List.range (order 112+1)).all (row 112 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<28 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27

theorem profile : Nonempty (Profile 112) :=
  profile_from_rows 112 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData112
