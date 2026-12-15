"""Restricted branching mathematical integer language, not C.
Assignments use simultaneous expression substitution in a symbolic environment.
Supports integer comparison branches. No loops, overflow, memory, or external calls.
"""
from aime_ir import compile_problem, certify, verify

def substitute(expr,env,depth=0):
    if depth>64:raise ValueError("expression depth")
    if type(expr) is int:return expr
    if type(expr) is str:
        if expr not in env:raise ValueError("unknown variable")
        return env[expr]
    if type(expr) is not list or len(expr)!=3 or expr[0] not in ("+","-","*"):
        raise ValueError("unsupported expression")
    return [expr[0],substitute(expr[1],env,depth+1),substitute(expr[2],env,depth+1)]

def relation(r,env):
    if type(r) is not list or len(r)!=3 or r[0] not in (">=",">"):
        raise ValueError("unsupported relation")
    return [r[0],substitute(r[1],env),substitute(r[2],env)]

def generate(variables,pre,statements,post):
    if type(variables) is not list or len(variables)>32 or any(type(v) is not str or not v for v in variables) or len(set(variables))!=len(variables):
        raise ValueError("invalid variables")
    if type(pre) is not list or type(statements) is not list or type(post) is not list or len(statements)>12 or len(post)>32:
        raise ValueError("program limit")
    env={v:v for v in variables}
    premises=[relation(r,env) for r in pre]
    compile_problem(variables,premises,[">=",0,0])
    obligations=[]
    budget=0
    def execute(body,states,depth=0):
        nonlocal budget
        if type(body) is not list or len(body)>12 or depth>6:
            raise ValueError("branch depth or body limit")
        for stmt in body:
            if type(stmt) is not list or not stmt:raise ValueError("statement")
            next_states=[]
            for current,assumptions in states:
                budget+=1
                if budget>256:raise ValueError("path budget")
                if stmt[0]=="assign" and len(stmt)==3 and type(stmt[1]) is str and stmt[1] in current:
                    value=substitute(stmt[2],current)
                    compile_problem(variables,[],[">=",value,0])
                    updated=dict(current);updated[stmt[1]]=value
                    next_states.append((updated,assumptions))
                elif stmt[0]=="assert" and len(stmt)==2:
                    goal=relation(stmt[1],current)
                    compile_problem(variables,assumptions,goal)
                    obligations.append((list(assumptions),goal))
                    next_states.append((current,assumptions))
                elif stmt[0]=="if" and len(stmt)==4:
                    guard=relation(stmt[1],current)
                    complement=[">" if guard[0]==">=" else ">=",guard[2],guard[1]]
                    for condition,arm in ((guard,stmt[2]),(complement,stmt[3])):
                        extended=assumptions+[condition]
                        compile_problem(variables,extended,[">=",0,0])
                        next_states.extend(execute(arm,[(dict(current),extended)],depth+1))
                else:raise ValueError("unsupported statement")
            if len(next_states)>64:raise ValueError("path limit")
            states=next_states
        return states
    for current,assumptions in execute(statements,[(env,premises)]):
        for r in post:
            goal=relation(r,current)
            compile_problem(variables,assumptions,goal)
            obligations.append((list(assumptions),goal))
    if len(obligations)>256:raise ValueError("obligation limit")
    if not obligations:raise ValueError("no obligations")
    return obligations

def prove_program(variables,pre,statements,post):
    obligations=generate(variables,pre,statements,post)
    return [certify(variables,p,g) for p,g in obligations]

def verify_program(variables,pre,statements,post,certificates):
    try:
        obs=generate(variables,pre,statements,post)
        if type(certificates) is not list or len(certificates)!=len(obs):return False
        return all(verify(variables,p,g,c) for (p,g),c in zip(obs,certificates))
    except (ValueError,TypeError,RecursionError):return False
