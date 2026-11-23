
#set document(
  title: "Hybrid QCP: Formal Semantics",
  author: "Hybrid QCP",
  description: "混合规约验证器的形式化规范草案；对照 Gradual C0，采用 QCP 的分离逻辑表示。",
)
#set page(
  paper: "a4",
  margin: (x: 20mm, top: 20mm, bottom: 19mm),
  numbering: "1",
  header: context if counter(page).get().first() > 1 {
    align(right, text(size: 8pt, fill: rgb("64748b"))[Hybrid QCP · Draft 0.5])
  },
)
#set text(font: ("Noto Sans CJK SC", "DejaVu Sans"), size: 10pt, lang: "zh")
#set par(justify: false, leading: 0.6em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(size: 16pt, weight: "bold", fill: rgb("1f2937"))
#show heading.where(level: 2): set text(size: 11.5pt, weight: "bold")
#show math.equation: set text(font: "New Computer Modern Math")
#show raw: set text(font: ("DejaVu Sans Mono", "New Computer Modern Math", "Noto Sans CJK SC"), size: 8pt)
#set math.equation(numbering: none)
#let fn(name) = math.op(name)

#align(center)[
  #text(size: 23pt, weight: "bold")[Hybrid Verifier]
]
#v(5mm)

= 断言语言

$
phi ::= & fn("emp") | P | fn("data_at")(a,T,v)
  | fn("undef_data_at")(a,T) \
 & | p(overline(e)) | phi * phi | exists z.phi
  | phi or phi | (e ? phi : phi).
$
$
tilde(phi) ::= & phi | text(fill: std.rgb("245ba7"), fn("NL")(n) and phi)
  | tilde(phi) * tilde(phi) | exists z.tilde(phi) \
 & | tilde(phi) or tilde(phi)
  | (e ? tilde(phi) : tilde(phi)).
$


// CPS definitions. Gray blocks and blue fragments use native Typst formatting.
// Each displayed code line has its own source line; no marker parser is used.
#let iff = math.arrow.l.r.double
#let source(body) = text(size: 8.5pt, fill: rgb("64748b"))[对照：#body]
#let ty(name) = text(size: 9pt, weight: "bold")[#name]

// #pagebreak()
= 程序状态

#grid(columns: (1.55fr, 1fr), column-gutter: 10pt, row-gutter: 8pt,
  [$e in "EXPR", s in "STMT"$], [程序表达式、语句],
  [$phi in "FORMULA", tilde(phi) in text(fill: std.rgb("245ba7"), "HFORMULA")$], [第一部分的形式／混合断言],
  [$r,t,overline("arg"),"bc" in "SVALUE"$], [接收者、值、实参、分支条件],
  [$delta in "SNAPSHOT"$], [原论文的堆内容快照],
  [$"id"(r;delta) in "SFIELD"$], [原论文的字段块],
  [$"id"(overline("arg");delta) in "SPREDICATE"$], [原论文的谓词块],
  [#text(fill: rgb("245ba7"))[$d in "RESOURCE"$]], [#text(fill: rgb("245ba7"))[QCP 空间资源，定义如下]],
  [$h_(?),h in text(fill: std.rgb("245ba7"), "HEAP" = "Bag"("RESOURCE"))$], [两个有限多重集],
  [$gamma in text(fill: std.rgb("245ba7"), Gamma = "VAR" arrow.r "ADDR")$], [#text(fill: rgb("245ba7"))[变量的存储地址；ADDR ⊆ SVALUE]],
  [$(id,"bc","pcs") in pi in Pi$], [路径条件栈],
  [#text(fill: rgb("245ba7"))[$"isHybrid" in {"true","false"}$]], [#text(fill: rgb("245ba7"))[路径的混合执行模式，独立于 NL 是否为空]],
  [#text(fill: rgb("245ba7"))[$eta in cal(P)("NLTEXT")$]], [#text(fill: rgb("245ba7"))[带逻辑绑定的 NL 描述]],
  [#text(fill: rgb("245ba7"))[$cal(V) in cal(P)("HybridVC")$]], [#text(fill: rgb("245ba7"))[当前路径的混合 VC]]
)

$ text(fill: std.rgb("245ba7"), d ::= fn("data_at")(a,T,v) | fn("undef_data_at")(a,T) | p(overline(t))). $

$ sigma=(text(fill: std.rgb("245ba7"), "isHybrid"),text(fill: std.rgb("245ba7"), eta),h_(?),h,text(fill: std.rgb("245ba7"), gamma),pi,text(fill: std.rgb("245ba7"), cal(V))) in Sigma_H, $
$ Sigma_H=text(fill: std.rgb("245ba7"), {"true","false"}) times text(fill: std.rgb("245ba7"), cal(P)("NLTEXT")) times "HEAP" times "HEAP" times text(fill: std.rgb("245ba7"), Gamma)
 times Pi times text(fill: std.rgb("245ba7"), cal(P)("HybridVC")). $


#text(fill: rgb("245ba7"))[$
overline(sigma)=("isHybrid",eta,h_(?),h,gamma,pi), quad
[overline(sigma)_s tack.r exists overline(z).overline(sigma)_t] in "HybridVC".
$]

// $ "RESULT"={"success"(),"failure"()}, $

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("pc-add(π, t)        : Π → SVALUE → Π") #linebreak()
  #raw("pc-push(π, id, bc)  : Π → ID → SVALUE → Π") #linebreak()
  #raw("pc-all(π)          : Π → P(SVALUE)") #linebreak()
  #raw("check(π,t)         : Π → SVALUE → {true, false}") #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("havoc(σ,X)         // 将 X 的存储内容替换为新的存在变量")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addcheck(σ,location,G) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  v := (location, σ/𝒱 ⊢ G)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  ")$cal(V)_f$#raw(" := ")$cal(V)_f$#raw(" ∪ {v}")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  return σ.𝒱 ∪ {v}")] #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("update(source_code,σ₁,s,σ₂) =")] #text(fill: rgb("245ba7"))[#raw("σ₂[η := LLM(source_code,σ₁,s,σ₂)]")]
]


#pagebreak()
= eval：表达式求值

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("eval(σ,e,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → EXPR → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → SVALUE → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("eval(σ, t, Q) = Q(σ, t)") #linebreak()
  #raw("eval(σ, x, Q) = ")#text(fill: rgb("245ba7"))[#raw("read(σ, σ.γ(x), T, Q)  \\\\QCP store local variables in heap")] #linebreak()
  #h(0pt) #linebreak()
  #raw("eval(σ₁, op(es), Q) =") #linebreak()
  #raw("  eval(σ₁, es, λσ₂,ts.") #linebreak()
  #raw("    Q(σ₂,op′(ts)))") #linebreak()
  #h(0pt) #linebreak()
  #raw("eval(σ₁, e.f, Q) =") #linebreak()
  #raw("  eval(σ₁, e, λσ₂,t.") #linebreak()
  #raw("    if (∃ ")#text(fill: rgb("245ba7"))[#raw("data_at(field(r,f),")$T_f$#raw(",δ)")]#raw(" ∈ σ₂.h .")
  #raw(" check(σ₂.π, r = t)) then") #linebreak()
  #raw("      Q(σ₂, δ)") #linebreak()
  #raw("    else if (∃ ")#text(fill: rgb("245ba7"))[#raw("data_at(field(r,f),")$T_f$#raw(",δ)")]#raw(" ∈ σ₂.h? .")
  #raw(" check(σ₂.π, r = t)) then") #linebreak()
  #raw("      Q(σ₂, δ)") #linebreak()
  #raw("    else if (")#text(fill: rgb("245ba7"))[#raw("σ₂.isHybrid")]#raw(") then") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₂,e.f,∃v. data_at(field(t,f),")$T_f$#raw(",v))")] #linebreak()
  #raw("      δ := fresh") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("      Q(σ₂{")] #linebreak()
  #raw("        h? := σ₂.h? ∪ {")#text(fill: rgb("245ba7"))[#raw("data_at(field(t,f),")$T_f$#raw(",δ)")]#raw("},") #linebreak()
  #raw("        π := pc-add(σ₂.π, {t ≠ null}),") #linebreak()
  #raw("        ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw("}, δ)") #linebreak()
  #raw("    else failure())") #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,*e,Q) = eval(σ,e, λu,a. read(u,a,T,Q))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,e₁ && e₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ,e₁, λu,b. branch(u,e₁,b,")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. eval(v,e₂, λw,c. Q(w,if c then 1 else 0)),")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. Q(v,0)))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,e₁ || e₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ,e₁, λu,b. branch(u,e₁,b,")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. Q(v,1),")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    λv. eval(v,e₂, λw,c. Q(w,if c then 1 else 0))))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("eval(σ,e₀ ? e₁ : e₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ,e₀, λu,b.")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    branch(u,e₀,b,λv. eval(v,e₁,Q),λv. eval(v,e₂,Q)))")] #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("read(σ,a,T,Q):")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if data_at(a′,T,v) ∈ σ.h  and check(σ.π,a=a′): return Q(σ,v)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if data_at(a′,T,v) ∈ σ.h? and check(σ.π,a=a′): return Q(σ,v)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  if ¬σ.isHybrid: return failure()")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  v := fresh")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  𝒱′ := addcheck(σ,a,∃z. data_at(a,T,z))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  return Q(σ[h? += data_at(a,T,v),")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("             π := pc-add(σ.π,{a ≠ null}), 𝒱 := 𝒱′],v)")] #linebreak()
]

The eval-p variant does not introduce run-time checks and eval-c does not extend the optimistic heap and path condition, because the aforementioned functionalities are not needed in these contexts.

#pagebreak()
= produce：加入断言

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("produce(σ,φ̃,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("HFORMULA")]#raw(" → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("produce(σ,emp,Q) = Q(σ)") #linebreak()
  #raw("produce(σ,P,Q) =") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  (Δh,P′) := expand(σ,P)")] #linebreak()
  #raw("  Q(σ[")#text(fill: rgb("245ba7"))[#raw("h := σ.h ⊎ Δh, ")]#raw("π := pc-add(σ.π,")#text(fill: rgb("245ba7"))[#raw("P′")]#raw(")])") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce(σ,data_at(a,T,v),Q) = Q(σ[h ⊎= data_at(a,T,v)])")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce(σ,undef_data_at(a,T),Q) = Q(σ[h ⊎= undef_data_at(a,T)])")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce(σ,p(ts),Q) = Q(σ[h ⊎= p(ts)])")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce(σ,NL(n) ∧ φ,Q) = produce(σ[isHybrid := true,η := join(σ.η,n)],φ,Q)")] #linebreak()
  #raw("produce(σ₁,φ̃₁ * φ̃₂,Q) =")
  #raw(" produce(σ₁,φ̃₁,λσ₂. produce(σ₂,φ̃₂,Q))") #linebreak()
  // #raw("produce(σ₁,φ̃₁ ∧ φ̃₂,Q) =")
  // #raw(" produce(σ₁,φ̃₁,λσ₂. produce(σ₂,φ̃₂,Q))") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce(σ,∃z.φ̃,Q) = produce(σ,φ̃[z:=α],Q)   where α = fresh")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("produce(σ,φ̃₁ ∨ φ̃₂,Q) =")]
  #text(fill: rgb("245ba7"))[#raw(" produce(σ,φ̃₁,Q) ∧ produce(σ,φ̃₂,Q)")] #linebreak()
  #raw("produce(σ₁,e ? φ̃₁ : φ̃₂,Q) =") #linebreak()
  #raw("  eval-p(σ₁,e,λσ₂,t.") #linebreak()
  #raw("    branch(σ₂,e,t,") #linebreak()
  #raw("      λσ₃. produce(σ₃,φ̃₁,Q),") #linebreak()
  #raw("      λσ₃. produce(σ₃,φ̃₂,Q)))")
]

#text(fill: rgb("245ba7"))[expand(σ,P) reuses initialized storage in σ.h and its symbolic values, including local-variable storage; Δh contains only newly introduced chunks. Bindings and resources are shared within each alternative. If P has no implicit reads, expand(σ,P) = (∅,P).]

= branch：分支与失败恢复

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("branch(σ,e,t,")$Q_T$#raw(",")$Q_F$#raw("):") #linebreak()
  #raw("  ")$pi_T$#raw(" := pc-push(σ.π,fresh,t)") #linebreak()
  #raw("  ")$pi_F$#raw(" := pc-push(σ.π,fresh,¬t)") #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[$sigma_T$#raw(" := σ[π := ")$pi_T$#raw("]")] #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[$sigma_F$#raw(" := σ[π := ")$pi_F$#raw("]")] #linebreak()
  #h(0pt) #linebreak()
  #raw("  if (")#text(fill: rgb("245ba7"))[#raw("σ.isHybrid")]#raw(") then") #linebreak()
  #raw("    ")$"res"_T$#raw(" := if ¬check(σ.π,¬t) then ")$Q_T$#raw("(")#text(fill: rgb("245ba7"))[$sigma_T$]#raw(") else failure()") #linebreak()
  #raw("    ")$"res"_F$#raw(" := if ¬check(σ.π,t)  then ")$Q_F$#raw("(")#text(fill: rgb("245ba7"))[$sigma_F$]#raw(") else failure()") #linebreak()
  #raw("    if ((")$"res"_T$#raw(" ∧ ¬")$"res"_F$#raw(") ∨ (¬")$"res"_T$#raw(" ∧ ")$"res"_F$#raw(")) then") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ,e,if ")$"res"_T$#raw(" then t else ¬t)")] #linebreak()
  #raw("    return ")$"res"_T$#raw(" ∨ ")$"res"_F$ #linebreak()
  #raw("  else") #linebreak()
  #raw("    return") #linebreak()
  #raw("      (if ¬check(σ.π,¬t) then ")$Q_T$#raw("(")#text(fill: rgb("245ba7"))[$sigma_T$]#raw(") else success()) ∧") #linebreak()
  #raw("      (if ¬check(σ.π,t)  then ")$Q_F$#raw("(")#text(fill: rgb("245ba7"))[$sigma_F$]#raw(") else success())")
]

#pagebreak()
= consume：外层接口

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume(σ,φ̃,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("HFORMULA")]#raw(" → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("consume(σ₁,φ,Q) =") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  σ₁ := σ₁[𝒱 := addcheck(σ₁,loc(φ),φ)]")] #linebreak()
  #raw("  σ₂ := consolidate(σ₁)") #linebreak()
  #raw("  consume′(σ₂,")#text(fill: rgb("245ba7"))[#raw("σ₂.isHybrid")]#raw(",σ₂.h?,σ₂.h,φ,λσ₃,h?′,h′. Q(σ₃[h? := h?′,h := h′]))") #linebreak()
  #h(0pt) #linebreak()
  #raw("consume(σ₁,")#text(fill: rgb("245ba7"))[#raw("NL(n) ∧ φ")]#raw(",Q) =") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  σ₁ := σ₁[𝒱 := addcheck(σ₁,loc(NL(n) ∧ φ),NL(n) ∧ φ)]")] #linebreak()
  #raw("  σ₂ := consolidate(σ₁)") #linebreak()
  #raw("  consume′(σ₂,")#text(fill: rgb("245ba7"))[#raw("true")]#raw(",σ₂.h?,σ₂.h,φ,λσ₃,h?′,h′.")
  #raw(" Q(σ₃[isHybrid := true,h? := ∅,h := ")#text(fill: rgb("245ba7"))[#raw("h′ ↾ σ₃.γ(L)")]#raw("]))") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("consume(σ,∃z.φ̃,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  σ := σ[𝒱 := addcheck(σ,loc(∃z.φ̃),∃z.φ̃)]")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  w := QCP-match(copy(σ),∃z.φ̃).witness")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  consume(σ,φ̃[z:=w],Q)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("consume(σ,φ̃₁ ∨ φ̃₂,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  σ := σ[𝒱 := addcheck(σ,loc(φ̃₁ ∨ φ̃₂),φ̃₁ ∨ φ̃₂)]")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  (i,θ) := QCP-match(copy(σ),φ̃₁ ∨ φ̃₂).choice")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  consume(σ,φ̃ᵢθ,Q)")] #linebreak()
  #h(0pt) #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("consolidate(σ) = σ[π := pc-add(σ.π,sep-facts(σ.h))]")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("sep-facts({c₁,…,cₙ}) = {addr(cᵢ) ≠ addr(cⱼ) | i < j, cᵢ,cⱼ ∈ STORAGE}")]
]

#text(fill: rgb("245ba7"))[These facts follow from the separating interpretation of ordinary storage chunks. They assert no separation within h? or between h? and h.]

QCP-match 表示底层的试匹配。


#text(fill: rgb("245ba7"))[L 是地址未向程序暴露的活跃局部变量。h ↾ γ(L) 只保留这些变量自身的存储块，不保留其指向的对象；这是 QCP 栈存储相对于原文清空整个堆的适配。]

== consume′：求值、递归与局部检查

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume′(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("{true,false}")]#raw(" → HEAP → HEAP → FORMULA →") #linebreak()
  #raw("  (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → HEAP → HEAP → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("consume′(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("emp")]#raw(",Q) = Q(σ,h?,h)") #linebreak()
  #raw("consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,P,Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],P,λσ₂,t.") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(P),t)")] #linebreak()
  #raw("    Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("π := pc-add(σ₃.π,{t}), 𝒱 := 𝒱′")]#raw(" ],h?,h))") #linebreak()
  #raw("consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₁ * φ₂,Q) =") #linebreak()
  #raw("  consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₁,λσ₂,h?′,h′. consume′(σ₂,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?′,h′,φ₂,Q))") #linebreak()
  #raw("consume′(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("∃z.φ")]#raw(",Q) = consume′(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("φ[z:=w")]#raw("],Q)") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  // w is the shared witness returned by QCP matching/unification.")] #linebreak()
  #raw("consume′(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("φ₁ ∨ φ₂")]#raw(",Q) = consume′(σ,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("φᵢ")]#raw(",Q)") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  // i and its instantiation come from QCP matching; retain residual VCs.")] #linebreak()
  #h(0pt) #linebreak()
  #raw("consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,e ? φ₁ : φ₂,Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],e,λσ₂,t.") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    branch(σ₃,e,t,") #linebreak()
  #raw("      λσ₄. consume′(σ₄,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₁,Q),") #linebreak()
  #raw("      λσ₄. consume′(σ₄,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,φ₂,Q)))") #linebreak()
]


#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,p(")$overline(e)$#raw("),Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],")$overline(e)$#raw(",λσ₂,")$overline(t)$#raw(".") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    (h′,b₁) := heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h,σ₃.π,p(")$overline(t)$#raw("))") #linebreak()
  #raw("    if ")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(" then") #linebreak()
  #raw("      (h?′,b₂) := heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h?,σ₃.π,p(")$overline(t)$#raw("))") #linebreak()
  #raw("      if ¬b₁ ∧ ¬b₂ then ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(p(")$overline(e)$#raw(")),p(")$overline(t)$#raw("))")] #linebreak()
  #raw("      else ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := σ₃.𝒱")] #linebreak()
  #raw("      Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw(" ],h?′,h′)") #linebreak()
  #raw("    else if b₁ then Q(σ₃,h?,h′)") #linebreak()
  #raw("    else failure())") #linebreak()
  #h(0pt) #linebreak()
]

#pagebreak()
#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("data_at(")$e_a$#raw(",T,")$e_v$#raw(")")]#raw(",Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],(")$e_a$#raw(",")$e_v$#raw("),λσ₂,(a,v).") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    (h′,b₁) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,v)")]#raw(")") #linebreak()
  #raw("    if ")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(" then") #linebreak()
  #raw("      (h?′,b₂) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h?,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,v)")]#raw(")") #linebreak()
  #raw("      if ¬b₁ ∧ ¬b₂ then ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(data_at(")$e_a$#raw(",T,")$e_v$#raw(")),data_at(a,T,v))")] #linebreak()
  #raw("      else ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := σ₃.𝒱")] #linebreak()
  #raw("      Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw(" ],h?′,h′)") #linebreak()
  #raw("    else if b₁ then Q(σ₃,h?,h′)") #linebreak()
  #raw("    else failure())") #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("consume′(σ₁,")#text(fill: rgb("245ba7"))[#raw("f?")]#raw(",h?,h,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(")$e_a$#raw(",T)")]#raw(",Q) =") #linebreak()
  #raw("  eval-c(σ₁[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := f?")]#raw(" ],")$e_a$#raw(",λσ₂,a.") #linebreak()
  #raw("    σ₃ := σ₂[ ")#text(fill: rgb("245ba7"))[#raw("isHybrid := σ₁.isHybrid")]#raw(" ]") #linebreak()
  #raw("    (h′,b₁) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(")") #linebreak()
  #raw("    if ")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(" then") #linebreak()
  #raw("      (h?′,b₂) := heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("σ₃.isHybrid")]#raw(",h?,σ₃.π,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(")") #linebreak()
  #raw("      if ¬b₁ ∧ ¬b₂ then ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₃,loc(undef_data_at(")$e_a$#raw(",T)),undef_data_at(a,T))")] #linebreak()
  #raw("      else ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := σ₃.𝒱")] #linebreak()
  #raw("      Q(σ₃[ ")#text(fill: rgb("245ba7"))[#raw("𝒱 := 𝒱′")]#raw(" ],h?′,h′)") #linebreak()
  #raw("    else if b₁ then Q(σ₃,h?,h′)") #linebreak()
  #raw("    else failure())") #linebreak()
]

== heap-rem-pred 与 heap-rem-acc

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,p(")$overline(t)$#raw(")) : ")#text(fill: rgb("245ba7"))[#raw("{true,false}")]#raw(" → HEAP → Π → ")#text(fill: rgb("245ba7"))[#raw("PREDICATE")]#raw(" →") #linebreak()
  #raw("  HEAP × {true,false}") #linebreak()
  #raw("heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,d) : ")#text(fill: rgb("245ba7"))[#raw("{true,false}")]#raw(" → HEAP → Π → ")#text(fill: rgb("245ba7"))[#raw("STORAGE")]#raw(" →") #linebreak()
  #raw("  HEAP × {true,false}") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("PREDICATE = {p(")$overline(t)$#raw(") | p is a declared predicate}")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("STORAGE = {data_at(a,T,v), undef_data_at(a,T)}")] #linebreak()
  #h(0pt) #linebreak()
  #raw("heap-rem-pred(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,p(")$overline(t)$#raw(")) =") #linebreak()
  #raw("  if ∃p(")$overline(r)$#raw(") ∈ K. check(π,")$and.big_i t_i = r_i$#raw(") then (K ∖ {p(")$overline(r)$#raw(")},true)") #linebreak()
  #raw("  else (∅,false)") #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,v)")]#raw(") =") #linebreak()
  #raw("  K′ := {c ∈ K | c ∈ ")#text(fill: rgb("245ba7"))[#raw("PREDICATE")]#raw("} ∪") #linebreak()
  #raw("        {c ∈ K | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw(" ∧") #linebreak()
  #raw("          (if ")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(" then ")#text(fill: rgb("245ba7"))[#raw("check(π,addr(c)≠a)")]#raw(" else ")#text(fill: rgb("245ba7"))[#raw("¬check(π,addr(c)=a)")]#raw(")}") #linebreak()
  #raw("  if ∃")#text(fill: rgb("245ba7"))[#raw("data_at(b,T,w)")]#raw(" ∈ K. check(π,")#text(fill: rgb("245ba7"))[#raw("a=b ∧ v=w")]#raw(") then (K′,true)") #linebreak()
  #raw("  else ({c ∈ K′ | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw("},false)") #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("heap-rem-acc(")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(",K,π,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(") =") #linebreak()
  #raw("  K′ := {c ∈ K | c ∈ ")#text(fill: rgb("245ba7"))[#raw("PREDICATE")]#raw("} ∪") #linebreak()
  #raw("        {c ∈ K | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw(" ∧") #linebreak()
  #raw("          (if ")#text(fill: rgb("245ba7"))[#raw("isHybrid")]#raw(" then ")#text(fill: rgb("245ba7"))[#raw("check(π,addr(c)≠a)")]#raw(" else ")#text(fill: rgb("245ba7"))[#raw("¬check(π,addr(c)=a)")]#raw(")}") #linebreak()
  #raw("  if (∃")#text(fill: rgb("245ba7"))[#raw("data_at(b,T,w)")]#raw(" ∈ K. check(π,a=b)) ∨") #linebreak()
  #raw("     (∃")#text(fill: rgb("245ba7"))[#raw("undef_data_at(b,T)")]#raw(" ∈ K. check(π,a=b)) then (K′,true)") #linebreak()
  #raw("  else ({c ∈ K′ | ")#text(fill: rgb("245ba7"))[#raw("c ∈ STORAGE")]#raw("},false)") #linebreak()
]

#pagebreak()
= exec：C 语句与 QCP 注释

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ,s,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → STMT → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("exec(σ,;,Q) = Q(σ)") #linebreak()
  #raw("exec(σ₁,s₁; s₂,Q) = exec(σ₁,s₁,λσ₂. exec(σ₂,s₂,Q))") #linebreak()
  #raw("exec(σ₁,if (e) {s₁} else {s₂},Q) =") #linebreak()
  #raw("  ")#raw("eval")#raw("(σ₁,e,λσ₂,t.") #linebreak()
  #raw("    branch(σ₂,e,t,λσ₃. exec(σ₃,{s₁},Q),λσ₃. exec(σ₃,{s₂},Q)))") #linebreak()
]

== 左值与写入

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("addr(σ,ℓ,Q) : ")$Sigma_H$#raw(" → LVALUE → (")$Sigma_H$#raw(" → ADDR → RESULT) → RESULT")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ,x,Q) = Q(σ,σ.γ(x))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ,*e,Q) = eval(σ,e,Q)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ₁,e->f,Q) = eval(σ₁,e,λσ₂,a. Q(σ₂,field(a,f)))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ₁,ℓ.f,Q) = addr(σ₁,ℓ,λσ₂,a. Q(σ₂,field(a,f)))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("addr(σ₁,e₁[e₂],Q) = eval(σ₁,e₁,λσ₂,a.")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  eval(σ₂,e₂,λσ₃,i. Q(σ₃,index(a,i,T))))")] #linebreak()
  #h(0pt) #linebreak()
  #raw("exec(σ₁,")#text(fill: rgb("245ba7"))[#raw("ℓ = e;")]#raw(",Q) =") #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[#raw("addr")]#raw("(σ₁,ℓ,λσ₂,a. eval(σ₂,e,λσ₃,t.") #linebreak()
  #raw("    consume(σ₃,")#text(fill: rgb("245ba7"))[#raw("undef_data_at(a,T)")]#raw(",λσ₄.") #linebreak()
  #raw("      produce(σ₄,")#text(fill: rgb("245ba7"))[#raw("data_at(a,T,t)")]#raw(",λσ₅.") #linebreak()
  #raw("        ")#text(fill: rgb("245ba7"))[#raw("Q")#raw("(update(source_code,σ₁,ℓ = e;,σ₅))")]#raw("))))") #linebreak()
]

== 声明与词法作用域

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,T x;,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  a := fresh stack address of type T")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  σ₂ := σ₁[γ(x) := a,h := σ₁.h ⊎ {undef_data_at(a,T)}] ")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  ")#raw("Q")#raw("(update(source_code,σ₁,T x;,σ₂))")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,T x = e;,Q) = exec(σ₁,T x;,λσ₂. exec(σ₂,x = e;,Q))")] #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,{s},Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  B := the lexical scope of this block")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  exec(σ₁,s,λσ₂. Q(leave(B,σ₂)))")] #linebreak()

]

#text(fill: rgb("245ba7"))[leave 删除本块声明的存储和失效缓存，恢复外层绑定并更新 η，随后进入同一个 Q；不清空对象堆。未初始化声明产生 undef_data_at。]

#pagebreak()
== 函数调用与资源改写

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ₁,")#text(fill: rgb("245ba7"))[#raw("x = f(")$overline(e)$#raw(");")]#raw(",Q) =") #linebreak()
  #raw("  eval(σ₁,")$overline(e)$#raw(",λσ₂,")$overline(t)$#raw(".") #linebreak()
  #raw("    ")#text(fill: rgb("245ba7"))[#raw("θ := instantiate(Require(f),Ensure(f),")$overline(t)$#raw(",σ₂)")] #linebreak()
  #raw("    ")#text(fill: rgb("245ba7"))[#raw("r := fresh(return_type(f))")] #linebreak()
  #raw("    consume(σ₂,")#text(fill: rgb("245ba7"))[#raw("Require(f)θ")]#raw(",λσ₃.") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("      σ₃ := σ₃[π := pc-add(σ₃.π,alloc-facts(f,σ₂,r))]")] #linebreak()
  #raw("      produce(σ₃,")#text(fill: rgb("245ba7"))[#raw("Ensure(f)θ[__return := r")]#raw("],λσ₄.") #linebreak()
  #raw("        ")#text(fill: rgb("245ba7"))[#raw("consume(σ₄,undef_data_at(σ₄.γ(x),Tₓ),λσ₅.")] #linebreak()
  #raw("          ")#text(fill: rgb("245ba7"))[#raw("produce(σ₅,data_at(σ₅.γ(x),Tₓ,r),λσ₆.")] #linebreak()
  #raw("            ")#text(fill: rgb("245ba7"))[#raw("Q(update(source_code,σ₁,x = f(")$overline(e)$#raw(");,σ₆))")]#raw(")))))") #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("alloc-facts(f,σ,r) = ∅                                      if f ∉ Allocators")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("alloc-facts(f,σ,r) = {r ≠ null} ∪")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  {a = null ∨ r + sizeof(*r) ≤ a ∨ a + n ≤ r | (a,n) ∈ regions(σ.h ∪ σ.h?), n ≠ unknown}")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  ∪ {r ≠ a | (a,unknown) ∈ regions(σ.h ∪ σ.h?)}             if f ∈ Allocators")] #linebreak()
  #h(0pt) #linebreak()
  #text(fill: rgb("245ba7"))[#raw("exec(σ₁,/*@ φ₁ which implies φ₂ */,Q) =")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  consume(σ₁,φ₁,λσ₂. produce(σ₂,φ₂,λσ₃.")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    σ₄ := update(source_code,σ₁,/*@ φ₁ which implies φ₂ */,σ₃)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    𝒱′ := addcheck(σ₁,loc(φ₁ which implies φ₂),σ₄/𝒱)")] #linebreak()
  #text(fill: rgb("245ba7"))[#raw("    ")#raw("Q")#raw("(σ₄[𝒱 := σ₄.𝒱 ∪ 𝒱′])))")] #linebreak()
]

#pagebreak()
== 循环

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("exec(σ₁,")#text(fill: rgb("245ba7"))[#raw("/*@ Inv Assert φ̃ */ while (e) {s}")]#raw(",Q) =") #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[#raw("σ₂ := havoc(σ₁,X)")] #linebreak()
  #raw("  ")$"res"_"body"$#raw(" := well-formed(") #linebreak()
  #raw("    ")#text(fill: rgb("245ba7"))[#raw("σ₂[isHybrid := false,η := ∅,h? := ∅,h := σ₂.h ↾ σ₂.γ(L)]")]#raw(",φ̃ ∧ e,λσ₃.") #linebreak()
  #raw("      exec(σ₃,")#raw("s")#raw(",λσ₄.") #linebreak()
  #raw("        eval(σ₄,e,λ")$sigma_e$#raw(",_.") #linebreak()
  #raw("          consume(σ₄[")#text(fill: rgb("245ba7"))[#raw("𝒱 := ")$sigma_e$#raw(".𝒱")]#raw("],φ̃,λσ₅.") #linebreak()
  #raw("            success()))))") #linebreak()
  #h(0pt) #linebreak()
  #raw("  ")$"res"_"after"$#raw(" := eval(σ₁,e,λ")$sigma_e$#raw(",_.") #linebreak()
  #raw("    consume(σ₁[")#text(fill: rgb("245ba7"))[#raw("𝒱 := ")$sigma_e$#raw(".𝒱")]#raw("],φ̃,λσ₂.") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("σ₃ := havoc(σ₂,X)")] #linebreak()
  #raw("      produce(σ₃,φ̃ ∧ ¬e,Q)))") #linebreak()
  #h(0pt) #linebreak()
  #raw("  if ")#text(fill: rgb("245ba7"))[#raw("σ₁.isHybrid")]#raw(" then") #linebreak()
  #raw("    if ¬")$"res"_"body"$#raw(" ∧ ")$"res"_"after"$#raw(" then") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("𝒱′ := addcheck(σ₁,loc(e),¬e)")] #linebreak()
  #raw("    return (¬")$"res"_"body"$#raw(" ∨ ")$"res"_"after"$#raw(") ∧ (")$"res"_"body"$#raw(" ∨ ")$"res"_"after"$#raw(")") #linebreak()
  #raw("  else return ")$"res"_"body"$#raw(" ∧ ")$"res"_"after"$ #linebreak()
]

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("well-formed(σ,φ̃,Q) : ")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → ")#text(fill: rgb("245ba7"))[#raw("HFORMULA")]#raw(" → (")#text(fill: rgb("245ba7"))[$Sigma_H$]#raw(" → RESULT) → RESULT") #linebreak()
  #raw("well-formed(σ₁,φ̃,Q) = produce(σ₁,φ̃,λσ₂.") #linebreak()
  #raw("  produce(σ₁[π := σ₂.π],φ̃,Q))") #linebreak()
]


#pagebreak()
= verify：函数契约与混合 VC

#block(width: 100%, inset: 9pt, fill: rgb("f4f6f9"), breakable: true)[
  #set text(size: 8pt)
  #set par(leading: 0.6em)
  #raw("verify(d) : FDECL ∪ PDECL → RESULT") #linebreak()
  #h(0pt) #linebreak()
  #raw("verify(function f) =") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  ")$cal(V)_f$#raw(" := ∅")] #linebreak()
  #raw("  ")#text(fill: rgb("245ba7"))[#raw("res := ")]#raw("well-formed(σ₀,")#text(fill: rgb("245ba7"))[#raw("Require(f)")]#raw(",λσ₁.") #linebreak()
  #raw("    well-formed(σ₁[")#text(fill: rgb("245ba7"))[#raw("isHybrid := false,η := ∅")]#raw(",h? := ∅,h := ")#text(fill: rgb("245ba7"))[#raw("σ₀.h")]#raw("],") #linebreak()
  #raw("      ")#text(fill: rgb("245ba7"))[#raw("Ensure(f)")]#raw(",λ_. success())") #linebreak()
  #raw("    ∧ exec(σ₁,body(f),λσ₂.") #linebreak()
  #raw("        consume(σ₂,")#text(fill: rgb("245ba7"))[#raw("Ensure(f)")]#raw(",λσ₃. success())))") #linebreak()
  #text(fill: rgb("245ba7"))[#raw("  return res ∧ (∀v ∈ ")$cal(V)_f$#raw(". LLM-Check(v) = supported)")] #linebreak()
  #h(0pt) #linebreak()
  #raw("verify(predicate p) = well-formed(σ₀,body(p),λ_. success())") #linebreak()
]

#include "../records/soundness-rule-amendments-20261031.typ"
